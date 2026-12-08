/// Whether the signed-in user is issued this API token.
///
/// A read token is issued immediately. A write token is issued only when
/// `confirmed` is true. An admin token is never issued from this page.
#[must_use]
pub fn issued(scope: &str, confirmed: bool) -> bool {
    match scope {
        "read" => true,
        "write" => confirmed,
        _ => false,
    }
}
