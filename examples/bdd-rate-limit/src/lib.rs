#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Decision {
    pub allowed: bool,
    pub rejected: bool,
    pub remaining: u64,
}

#[must_use]
pub fn evaluate(limit: u64, used: u64, cost: u64) -> Decision {
    let remaining = limit.saturating_sub(used);
    let allowed = used <= limit && cost <= remaining;
    Decision {
        allowed,
        rejected: !allowed,
        remaining: if allowed { remaining - cost } else { remaining },
    }
}
