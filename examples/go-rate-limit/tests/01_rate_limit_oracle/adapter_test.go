package oracle

import "github.com/minikin/bluffproof/examples/go-rate-limit/ratelimit"

func evaluate(input Input) Output {
	decision := ratelimit.Charge(input.Limit, input.Used, input.Cost)
	return Output{
		Allowed:   decision.Allowed,
		Rejected:  !decision.Allowed,
		Remaining: decision.Remaining,
	}
}
