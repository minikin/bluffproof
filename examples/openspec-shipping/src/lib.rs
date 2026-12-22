/// The heaviest parcel that ships, in grams.
const MAX_GRAMS: u64 = 30_000;
const BASE_CENTS: u64 = 400;

/// Where a parcel goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Zone {
    Domestic,
    International,
}

/// The price in cents of shipping a parcel, or `None` for one that is too heavy.
///
/// Each started kilogram costs the zone's rate on top of the base price.
#[must_use]
pub fn quote(weight_grams: u64, zone: Zone) -> Option<u64> {
    let rate = match zone {
        Zone::Domestic => 100,
        Zone::International => 250,
    };
    (weight_grams <= MAX_GRAMS).then(|| BASE_CENTS + weight_grams.div_ceil(1000) * rate)
}
