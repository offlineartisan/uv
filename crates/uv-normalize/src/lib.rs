use std::error::Error;
use std::fmt::{Display, Formatter};
use std::mem::MaybeUninit;

pub use extra_name::{DefaultExtras, ExtraName};
pub use group_name::{DEV_DEPENDENCIES, DefaultGroups, GroupName, PipGroupName};
pub use package_name::PackageName;
pub use variant::{InvalidVariantComponent, VariantFeature, VariantNamespace, VariantValue};

use uv_small_str::SmallString;

mod extra_name;
mod group_name;
mod package_name;
mod variant;

/// Sentinel value in [`NORMALIZE_TABLE`] for bytes disallowed in PEP 503 names.
///
/// Every valid normalized byte is strictly ASCII (`< 0x80`), so bitwise-ORing table lookups
/// detects any invalid byte across an entire slice with a single high-bit check.
const INVALID_BYTE: u8 = 0x80;

/// Maximum byte length normalized in a stack buffer before falling back to heap allocation.
const STACK_BUF_SIZE: usize = 128;

/// Maps each byte to its PEP 503 normalized ASCII byte (`a`–`z`, `0`–`9`, `-`) or
/// [`INVALID_BYTE`] (`0x80`) when invalid.
const NORMALIZE_TABLE: [u8; 256] = {
    let mut table = [INVALID_BYTE; 256];
    let mut byte = b'a';
    while byte <= b'z' {
        table[byte as usize] = byte;
        byte += 1;
    }
    let mut byte = b'A';
    while byte <= b'Z' {
        table[byte as usize] = byte.to_ascii_lowercase();
        byte += 1;
    }
    let mut byte = b'0';
    while byte <= b'9' {
        table[byte as usize] = byte;
        byte += 1;
    }
    table[b'-' as usize] = b'-';
    table[b'_' as usize] = b'-';
    table[b'.' as usize] = b'-';
    table
};

/// Returns `true` if a [`NORMALIZE_TABLE`] entry represents an ASCII letter or digit.
///
/// Valid normalized outputs are `b'-'` (`0x2d`), `b'0'..=b'9'` (`0x30..=0x39`), and
/// `b'a'..=b'z'` (`0x61..=0x7a`), while invalid bytes map to [`INVALID_BYTE`] (`0x80`).
#[inline]
const fn is_alphanumeric_mapped(mapped: u8) -> bool {
    mapped > b'-' && mapped < INVALID_BYTE
}

#[cold]
#[inline(never)]
fn invalid_name_error(name: &str) -> InvalidNameError {
    InvalidNameError(name.to_string())
}

/// Validate and normalize an unowned package, extra, or group name.
pub(crate) fn validate_and_normalize_ref(
    name: impl AsRef<str>,
) -> Result<SmallString, InvalidNameError> {
    let name = name.as_ref();
    let bytes = name.as_bytes();
    let Some(&first) = bytes.first() else {
        return Err(invalid_name_error(name));
    };
    let Some(&last) = bytes.last() else {
        return Err(invalid_name_error(name));
    };
    if !is_alphanumeric_mapped(NORMALIZE_TABLE[usize::from(first)])
        || !is_alphanumeric_mapped(NORMALIZE_TABLE[usize::from(last)])
    {
        return Err(invalid_name_error(name));
    }

    if bytes.len() > STACK_BUF_SIZE {
        return normalize_long(name);
    }

    let mut buffer = [MaybeUninit::<u8>::uninit(); STACK_BUF_SIZE];
    let destination = &mut buffer[..bytes.len()];
    let mut invalid_mask = 0u8;
    let mut previous = 0u8;
    let mut output_len = bytes.len();

    for (index, &byte) in bytes.iter().enumerate() {
        let mapped = NORMALIZE_TABLE[usize::from(byte)];
        invalid_mask |= mapped;
        if mapped == b'-' && previous == b'-' {
            // Collapse consecutive separators into a single `-` from `index` onward.
            output_len = index;
            for &tail_byte in &bytes[index + 1..] {
                let tail_mapped = NORMALIZE_TABLE[usize::from(tail_byte)];
                invalid_mask |= tail_mapped;
                if tail_mapped == b'-' && previous == b'-' {
                    continue;
                }
                if let Some(slot) = destination.get_mut(output_len) {
                    slot.write(tail_mapped);
                    output_len += 1;
                }
                previous = tail_mapped;
            }
            break;
        }
        destination[index].write(mapped);
        previous = mapped;
    }

    if invalid_mask & INVALID_BYTE != 0 {
        return Err(invalid_name_error(name));
    }

    // SAFETY: Every element in `destination[..output_len]` was initialized with a value from
    // `NORMALIZE_TABLE`, and `invalid_mask < INVALID_BYTE` guarantees every written byte is
    // strictly ASCII (`0x00..=0x7f`), so the slice is initialized and valid UTF-8.
    #[expect(unsafe_code)]
    let normalized = unsafe {
        let slice = std::slice::from_raw_parts(destination.as_ptr().cast::<u8>(), output_len);
        std::str::from_utf8_unchecked(slice)
    };
    Ok(SmallString::from(normalized))
}

/// Scan `name` for the first byte that requires normalization.
///
/// Returns `Ok(None)` if `name` is already valid and normalized, `Ok(Some(index))` if
/// `name[..index]` is already valid and normalized while normalization must resume at `index`,
/// or `Err` if `name` is invalid.
fn first_unnormalized_byte(name: &str) -> Result<Option<usize>, InvalidNameError> {
    let bytes = name.as_bytes();
    let Some(&first) = bytes.first() else {
        return Err(invalid_name_error(name));
    };
    let Some(&last) = bytes.last() else {
        return Err(invalid_name_error(name));
    };
    if !is_alphanumeric_mapped(NORMALIZE_TABLE[usize::from(first)])
        || !is_alphanumeric_mapped(NORMALIZE_TABLE[usize::from(last)])
    {
        return Err(invalid_name_error(name));
    }

    let mut previous_dash = false;
    for (index, &byte) in bytes.iter().enumerate() {
        let mapped = NORMALIZE_TABLE[usize::from(byte)];
        if mapped != byte {
            if mapped >= INVALID_BYTE {
                return Err(invalid_name_error(name));
            }
            return Ok(Some(index));
        }
        if byte == b'-' {
            if previous_dash {
                return Ok(Some(index));
            }
            previous_dash = true;
        } else {
            previous_dash = false;
        }
    }

    Ok(None)
}

/// Validate and normalize a name longer than [`STACK_BUF_SIZE`] bytes.
#[cold]
#[inline(never)]
fn normalize_long(name: &str) -> Result<SmallString, InvalidNameError> {
    let Some(start) = first_unnormalized_byte(name)? else {
        return Ok(SmallString::from(name));
    };

    let bytes = name.as_bytes();
    let mut normalized = Vec::with_capacity(bytes.len());
    normalized.extend_from_slice(&bytes[..start]);

    let mut previous_dash = start > 0 && bytes[start - 1] == b'-';
    let mut invalid_mask = 0u8;
    for &byte in &bytes[start..] {
        let mapped = NORMALIZE_TABLE[usize::from(byte)];
        invalid_mask |= mapped;
        if mapped == b'-' {
            if previous_dash {
                continue;
            }
            previous_dash = true;
        } else {
            previous_dash = false;
        }
        normalized.push(mapped);
    }

    if invalid_mask & INVALID_BYTE != 0 {
        return Err(invalid_name_error(name));
    }

    // SAFETY: `bytes[..start]` was verified valid ASCII by `first_unnormalized_byte`, and
    // `invalid_mask < INVALID_BYTE` guarantees every byte pushed from `NORMALIZE_TABLE` is
    // strictly ASCII (`0x00..=0x7f`), so `normalized` is valid UTF-8.
    #[expect(unsafe_code)]
    let normalized = unsafe { std::str::from_utf8_unchecked(&normalized) };
    Ok(SmallString::from(normalized))
}

/// Invalid [`PackageName`] or [`ExtraName`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InvalidNameError(String);

impl Display for InvalidNameError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Not a valid package or extra name: \"{}\". Names must start and end with a letter or \
            digit and may only contain -, _, ., and alphanumeric characters.",
            self.0
        )
    }
}

impl Error for InvalidNameError {}

/// Path didn't end with `pyproject.toml`
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InvalidPipGroupPathError(String);

impl Display for InvalidPipGroupPathError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "The `--group` path is required to end in `pyproject.toml` for compatibility with pip; got: {}",
            self.0,
        )
    }
}
impl Error for InvalidPipGroupPathError {}

/// Possible errors from reading a [`PipGroupName`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InvalidPipGroupError {
    Name(InvalidNameError),
    Path(InvalidPipGroupPathError),
}

impl Display for InvalidPipGroupError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Name(e) => e.fmt(f),
            Self::Path(e) => e.fmt(f),
        }
    }
}
impl Error for InvalidPipGroupError {}
impl From<InvalidNameError> for InvalidPipGroupError {
    fn from(value: InvalidNameError) -> Self {
        Self::Name(value)
    }
}
impl From<InvalidPipGroupPathError> for InvalidPipGroupError {
    fn from(value: InvalidPipGroupPathError) -> Self {
        Self::Path(value)
    }
}

#[cfg(test)]
mod tests {
    use test_case::test_case;

    use super::*;

    #[test_case("friendly-bard"; "normalized")]
    #[test_case("Friendly-Bard"; "title_case")]
    #[test_case("FRIENDLY-BARD"; "uppercase")]
    #[test_case("friendly.bard"; "dot_separator")]
    #[test_case("friendly_bard"; "underscore_separator")]
    #[test_case("friendly--bard"; "double_dash_separator")]
    #[test_case("friendly-.bard"; "dash_dot_separator")]
    #[test_case("friendly-_bard"; "dash_underscore_separator")]
    #[test_case("friendly._bard"; "dot_underscore_separator")]
    #[test_case("FrIeNdLy-._.-bArD"; "mixed_case_and_separators")]
    fn normalize(input: &str) {
        assert_eq!(
            validate_and_normalize_ref(input).unwrap().as_ref(),
            "friendly-bard"
        );
    }

    #[test_case("a", "a"; "single_lowercase")]
    #[test_case("A", "a"; "single_uppercase")]
    #[test_case("0", "0"; "single_digit")]
    #[test_case("a--b__c..d", "a-b-c-d"; "multiple_separator_runs")]
    #[test_case("a----b", "a-b"; "long_dash_run")]
    #[test_case("PyYAML", "pyyaml"; "camel_case")]
    #[test_case("typing_extensions", "typing-extensions"; "underscore_name")]
    #[test_case("zope.interface", "zope-interface"; "dotted_name")]
    fn normalize_cases(input: &str, expected: &str) {
        assert_eq!(
            validate_and_normalize_ref(input).unwrap().as_ref(),
            expected
        );
    }

    #[test_case("friendly-bard", None; "normalized_with_dash")]
    #[test_case("friendlybard", None; "normalized_without_dash")]
    #[test_case("friendly.bard", Some(8); "dot_separator")]
    #[test_case("friendly.BARD", Some(8); "dot_separator_and_uppercase")]
    #[test_case("friendly_bard", Some(8); "underscore_separator")]
    #[test_case("friendly--bard", Some(9); "double_dash_separator")]
    #[test_case("friendly-.bard", Some(9); "dash_dot_separator")]
    #[test_case("FrIeNdLy-._.-bArD", Some(0); "mixed_case_and_separators")]
    fn check(input: &str, expected: Option<usize>) {
        assert_eq!(
            first_unnormalized_byte(input).unwrap(),
            expected,
            "{input:?}"
        );
    }

    #[test_case("friendly-bard")]
    #[test_case("1okay")]
    #[test_case("okay2")]
    fn unchanged(input: &str) {
        assert_eq!(validate_and_normalize_ref(input).unwrap().as_ref(), input);
        assert_eq!(first_unnormalized_byte(input).unwrap(), None);
    }

    #[test_case(""; "empty")]
    #[test_case("-"; "single_dash")]
    #[test_case("_"; "single_underscore")]
    #[test_case("."; "single_dot")]
    #[test_case(" starts-with-space"; "leading_space")]
    #[test_case("-starts-with-dash"; "leading_dash")]
    #[test_case("_starts-with-underscore"; "leading_underscore")]
    #[test_case(".starts-with-dot"; "leading_dot")]
    #[test_case("ends-with-dash-"; "trailing_dash")]
    #[test_case("ends-with-underscore_"; "trailing_underscore")]
    #[test_case("ends-with-dot."; "trailing_dot")]
    #[test_case("ends-with-space "; "trailing_space")]
    #[test_case("Upper-Trailing-"; "uppercase_with_trailing_dash")]
    #[test_case("Upper-Trailing!"; "uppercase_with_trailing_invalid")]
    #[test_case("includes!invalid-char"; "punctuation")]
    #[test_case("space in middle"; "internal_space")]
    #[test_case("alpha-α"; "non_ascii")]
    #[test_case("a-α-b"; "internal_non_ascii")]
    fn failures(input: &str) {
        assert_eq!(
            validate_and_normalize_ref(input).unwrap_err(),
            InvalidNameError(input.to_string())
        );
        assert_eq!(
            first_unnormalized_byte(input).unwrap_err(),
            InvalidNameError(input.to_string())
        );
    }

    #[test_case("Upper!Invalid"; "invalid_after_uppercase")]
    #[test_case("a-_!b"; "invalid_after_collapsed_separator")]
    #[test_case("a!-_b"; "invalid_before_collapsed_separator")]
    #[test_case("a--b!c"; "invalid_after_double_dash")]
    #[test_case("a\0b"; "nul_byte")]
    #[test_case("a\x7fb"; "del_byte")]
    fn deferred_failures(input: &str) {
        assert_eq!(
            validate_and_normalize_ref(input).unwrap_err(),
            InvalidNameError(input.to_string())
        );
    }

    #[test_case(STACK_BUF_SIZE; "at_stack_cutoff")]
    #[test_case(STACK_BUF_SIZE + 1; "above_stack_cutoff")]
    #[test_case(STACK_BUF_SIZE * 2; "double_stack_cutoff")]
    fn stack_cutoff_boundaries(length: usize) {
        // Already normalized at exact length.
        let normalized = "a".repeat(length);
        assert_eq!(
            validate_and_normalize_ref(&normalized).unwrap().as_ref(),
            normalized
        );

        // Uppercase at first byte and last byte.
        let upper_start = format!("A{}", "a".repeat(length - 1));
        assert_eq!(
            validate_and_normalize_ref(&upper_start).unwrap().as_ref(),
            normalized
        );
        let upper_end = format!("{}Z", "a".repeat(length - 1));
        assert_eq!(
            validate_and_normalize_ref(&upper_end).unwrap().as_ref(),
            format!("{}z", "a".repeat(length - 1))
        );

        // Separator collapse across `-_` right after an already-normalized prefix.
        let dash_underscore = format!("{}-_b", "a".repeat(length - 3));
        assert_eq!(
            validate_and_normalize_ref(&dash_underscore)
                .unwrap()
                .as_ref(),
            format!("{}-b", "a".repeat(length - 3))
        );

        // Double dash collapse right after an already-normalized prefix.
        let double_dash = format!("{}--b", "a".repeat(length - 3));
        assert_eq!(
            validate_and_normalize_ref(&double_dash).unwrap().as_ref(),
            format!("{}-b", "a".repeat(length - 3))
        );

        // Long separator run collapsing to 3 bytes.
        let collapsed = format!("a{}b", "_".repeat(length - 2));
        assert_eq!(
            validate_and_normalize_ref(&collapsed).unwrap().as_ref(),
            "a-b"
        );

        // Invalid byte after uppercase near the end of the string.
        let invalid_tail = format!("A{}!b", "a".repeat(length - 3));
        assert_eq!(
            validate_and_normalize_ref(&invalid_tail).unwrap_err(),
            InvalidNameError(invalid_tail)
        );

        // Invalid byte inside an otherwise lowercase long string.
        let invalid_middle = format!(
            "{}!{}",
            "a".repeat(length / 2),
            "b".repeat(length - length / 2 - 1)
        );
        assert_eq!(
            validate_and_normalize_ref(&invalid_middle).unwrap_err(),
            InvalidNameError(invalid_middle)
        );
    }
}
