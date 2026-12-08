/// Whether this request is allowed.
///
/// Read is always allowed, off is never allowed, and write is allowed only when
/// `confirmed` is true.
#[must_use]
pub fn allowed(mode: &str, confirmed: bool) -> bool {
    match mode {
        "read" => true,
        "write" => confirmed,
        _ => false,
    }
}
