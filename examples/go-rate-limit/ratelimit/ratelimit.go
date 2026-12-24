// Package ratelimit decides whether a request fits into a fixed window.
package ratelimit

// Decision is the answer to one request.
type Decision struct {
	Allowed   bool
	Remaining uint64
}

// Charge takes cost from what is left of limit. A request that costs more than that is rejected,
// and takes nothing.
func Charge(limit, used, cost uint64) Decision {
	if used > limit {
		return Decision{Allowed: false, Remaining: 0}
	}
	// used+cost could overflow. A difference cannot.
	left := limit - used
	if cost > left {
		return Decision{Allowed: false, Remaining: left}
	}
	return Decision{Allowed: true, Remaining: left - cost}
}
