// Package permissions decides who may do what with a document in a team workspace.
package permissions

// Role is what an account may do in the whole workspace.
type Role string

const (
	Viewer Role = "viewer"
	Editor Role = "editor"
	Admin  Role = "admin"
)

// Action is what an account wants to do with a document.
type Action string

const (
	Read   Action = "read"
	Edit   Action = "edit"
	Delete Action = "delete"
	Share  Action = "share"
)

// State is the state of a document.
type State string

const (
	Open     State = "open"
	Locked   State = "locked"
	Archived State = "archived"
)

// Reason explains a decision.
type Reason string

const (
	Granted          Reason = "granted"
	AccountSuspended Reason = "accountSuspended"
	NotPermitted     Reason = "notPermitted"
	DocumentLocked   Reason = "documentLocked"
	DocumentArchived Reason = "documentArchived"
)

// Request is one account that asks for one action on one document.
type Request struct {
	Role      Role
	Action    Action
	Owner     bool // the account owns the document
	Suspended bool // the account is suspended
	State     State
}

// Decision is the answer to a request.
type Decision struct {
	Allowed bool
	Reason  Reason
}

// Decide answers a request. The order of the checks decides which reason the caller sees.
func Decide(r Request) Decision {
	if r.Suspended {
		return deny(AccountSuspended)
	}
	if !permitted(r) {
		return deny(NotPermitted)
	}
	switch r.State {
	case Open:
	case Locked:
		if r.Action == Edit || r.Action == Delete {
			return deny(DocumentLocked)
		}
	case Archived:
		if r.Action == Edit || r.Action == Share {
			return deny(DocumentArchived)
		}
	default:
		return deny(NotPermitted)
	}
	return Decision{Allowed: true, Reason: Granted}
}

// permitted looks at the role and the ownership only. An unknown action is never permitted, and an
// unknown role has the permissions of a viewer.
func permitted(r Request) bool {
	switch r.Action {
	case Read:
		return true
	case Edit:
		return r.Owner || r.Role == Editor || r.Role == Admin
	case Delete, Share:
		return r.Owner || r.Role == Admin
	default:
		return false
	}
}

func deny(reason Reason) Decision {
	return Decision{Allowed: false, Reason: reason}
}
