package oracle

import "github.com/minikin/bluffproof/examples/openspec-permissions/permissions"

func evaluate(input Input) Output {
	decision := permissions.Decide(permissions.Request{
		Role:      permissions.Role(input.Role),
		Action:    permissions.Action(input.Action),
		Owner:     input.IsOwner,
		Suspended: input.IsSuspended,
		State:     permissions.State(input.DocumentState),
	})
	return Output{Allowed: decision.Allowed, Reason: OutputReason(decision.Reason)}
}
