import Lean.Data.Json
import Specs.OracleWire

namespace Specs.IdentityPermissions

open Lean (FromJson Json ToJson)

-- BEGIN GENERATED TYPES (do not edit; regenerate with: bluffproof compile)
inductive SpecInput_Action_Enum where
  | «read»
  | «edit»
  | «delete»
  | «share»
  deriving Repr, DecidableEq, FromJson, ToJson

inductive SpecInput_DocumentState_Enum where
  | «open»
  | «locked»
  | «archived»
  deriving Repr, DecidableEq, FromJson, ToJson

inductive SpecInput_Role_Enum where
  | «viewer»
  | «editor»
  | «admin»
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecInput where
  action : SpecInput_Action_Enum
  documentState : SpecInput_DocumentState_Enum
  isOwner : Bool
  isSuspended : Bool
  role : SpecInput_Role_Enum
  deriving Repr, DecidableEq, FromJson, ToJson

inductive SpecOutput_Reason_Enum where
  | «granted»
  | «accountSuspended»
  | «notPermitted»
  | «documentLocked»
  | «documentArchived»
  deriving Repr, DecidableEq, FromJson, ToJson

structure SpecOutput where
  allowed : Bool
  reason : SpecOutput_Reason_Enum
  deriving Repr, DecidableEq, FromJson, ToJson

-- END GENERATED TYPES

  /-- What the role or the ownership gives, before the state of the document counts. -/
  def hasPermission (input : SpecInput) : Bool :=
    match input.action with
    | .read => true
    | .edit => input.isOwner || input.role != .viewer
    | .delete | .share => input.isOwner || input.role == .admin

  /-- What the state of the document rules out for everyone, with the reason. -/
  def blockedBy (input : SpecInput) : Option SpecOutput_Reason_Enum :=
    match input.documentState, input.action with
    | .locked, .edit | .locked, .delete => some .documentLocked
    | .archived, .edit | .archived, .share => some .documentArchived
    | _, _ => none

  def evaluate (input : SpecInput) : SpecOutput :=
    if input.isSuspended then { allowed := false, reason := .accountSuspended }
    else if hasPermission input then
      match blockedBy input with
      | some reason => { allowed := false, reason := reason }
      | none => { allowed := true, reason := .granted }
    else { allowed := false, reason := .notPermitted }


-- BEGIN GENERATED WIRE (do not edit; regenerate with: bluffproof compile)

def evalWireJson (j : Json) : Except String Json := do
    OracleWire.checkExactKeys "payload" ["action", "documentState", "isOwner", "isSuspended", "role"] j
    OracleWire.requireStrField "payload" "action" j
    OracleWire.requireStrField "payload" "documentState" j
    OracleWire.requireStrField "payload" "role" j
    let input ← Lean.fromJson? (α := SpecInput) j
    let encoded := Lean.toJson (_root_.Specs.IdentityPermissions.evaluate input)
    OracleWire.checkExactKeys "result" ["allowed", "reason"] encoded
    OracleWire.requireStrField "result" "reason" encoded
    pure encoded

-- END GENERATED WIRE
-- BEGIN GENERATED EXAMPLES (do not edit; regenerate with: bluffproof compile)
-- Scenario: Suspended owner edits their own document
example : evaluate ({ action := SpecInput_Action_Enum.«edit», documentState := SpecInput_DocumentState_Enum.«open», isOwner := true, isSuspended := true, role := SpecInput_Role_Enum.«editor» : SpecInput }) = { allowed := false, reason := SpecOutput_Reason_Enum.«accountSuspended» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Suspended admin reads a locked document
example : evaluate ({ action := SpecInput_Action_Enum.«read», documentState := SpecInput_DocumentState_Enum.«locked», isOwner := false, isSuspended := true, role := SpecInput_Role_Enum.«admin» : SpecInput }) = { allowed := false, reason := SpecOutput_Reason_Enum.«accountSuspended» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Viewer reads an archived document
example : evaluate ({ action := SpecInput_Action_Enum.«read», documentState := SpecInput_DocumentState_Enum.«archived», isOwner := false, isSuspended := false, role := SpecInput_Role_Enum.«viewer» : SpecInput }) = { allowed := true, reason := SpecOutput_Reason_Enum.«granted» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Viewer edits their own document
example : evaluate ({ action := SpecInput_Action_Enum.«edit», documentState := SpecInput_DocumentState_Enum.«open», isOwner := true, isSuspended := false, role := SpecInput_Role_Enum.«viewer» : SpecInput }) = { allowed := true, reason := SpecOutput_Reason_Enum.«granted» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Viewer edits a locked document of someone else
example : evaluate ({ action := SpecInput_Action_Enum.«edit», documentState := SpecInput_DocumentState_Enum.«locked», isOwner := false, isSuspended := false, role := SpecInput_Role_Enum.«viewer» : SpecInput }) = { allowed := false, reason := SpecOutput_Reason_Enum.«notPermitted» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Owner deletes their own document
example : evaluate ({ action := SpecInput_Action_Enum.«delete», documentState := SpecInput_DocumentState_Enum.«open», isOwner := true, isSuspended := false, role := SpecInput_Role_Enum.«editor» : SpecInput }) = { allowed := true, reason := SpecOutput_Reason_Enum.«granted» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Editor shares a document of someone else
example : evaluate ({ action := SpecInput_Action_Enum.«share», documentState := SpecInput_DocumentState_Enum.«open», isOwner := false, isSuspended := false, role := SpecInput_Role_Enum.«editor» : SpecInput }) = { allowed := false, reason := SpecOutput_Reason_Enum.«notPermitted» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Admin deletes a locked document
example : evaluate ({ action := SpecInput_Action_Enum.«delete», documentState := SpecInput_DocumentState_Enum.«locked», isOwner := false, isSuspended := false, role := SpecInput_Role_Enum.«admin» : SpecInput }) = { allowed := false, reason := SpecOutput_Reason_Enum.«documentLocked» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Owner shares a locked document
example : evaluate ({ action := SpecInput_Action_Enum.«share», documentState := SpecInput_DocumentState_Enum.«locked», isOwner := true, isSuspended := false, role := SpecInput_Role_Enum.«viewer» : SpecInput }) = { allowed := true, reason := SpecOutput_Reason_Enum.«granted» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Owner edits an archived document
example : evaluate ({ action := SpecInput_Action_Enum.«edit», documentState := SpecInput_DocumentState_Enum.«archived», isOwner := true, isSuspended := false, role := SpecInput_Role_Enum.«editor» : SpecInput }) = { allowed := false, reason := SpecOutput_Reason_Enum.«documentArchived» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- Scenario: Admin deletes an archived document
example : evaluate ({ action := SpecInput_Action_Enum.«delete», documentState := SpecInput_DocumentState_Enum.«archived», isOwner := false, isSuspended := false, role := SpecInput_Role_Enum.«admin» : SpecInput }) = { allowed := true, reason := SpecOutput_Reason_Enum.«granted» : SpecOutput } := by
  first | decide | (simp [evaluate]; done) | rfl | decide +kernel | (simp [evaluate]; decide +kernel)

-- END GENERATED EXAMPLES


-- Rule 1: A suspended account is always denied
theorem rule_1_a_suspended_account_is_always_denied (input : SpecInput)
    (suspended : input.isSuspended = true) :
    (evaluate input).allowed = false ∧ (evaluate input).reason = .accountSuspended := by
  grind [evaluate]

-- Rule 2: Every other account may read
theorem rule_2_every_other_account_may_read (input : SpecInput)
    (inUse : input.isSuspended = false) (read : input.action = .read) :
    (evaluate input).allowed = true ∧ (evaluate input).reason = .granted := by
  grind [evaluate, hasPermission, blockedBy]

-- Rule 3: Editing needs an editor, an admin or the owner
theorem rule_3_editing_needs_an_editor_an_admin_or_the_owner (input : SpecInput)
    (inUse : input.isSuspended = false) (edit : input.action = .edit) :
    ((input.role = .editor ∨ input.role = .admin ∨ input.isOwner = true) →
      input.documentState = .open →
        (evaluate input).allowed = true ∧ (evaluate input).reason = .granted) ∧
    (¬(input.role = .editor ∨ input.role = .admin ∨ input.isOwner = true) →
      (evaluate input).allowed = false ∧ (evaluate input).reason = .notPermitted) := by
  cases role : input.role <;> grind [evaluate, hasPermission, blockedBy]

-- Rule 4: Deleting and sharing need an admin or the owner
theorem rule_4_deleting_and_sharing_need_an_admin_or_the_owner (input : SpecInput)
    (inUse : input.isSuspended = false)
    (deleteOrShare : input.action = .delete ∨ input.action = .share) :
    ((input.role = .admin ∨ input.isOwner = true) →
      input.documentState = .open →
        (evaluate input).allowed = true ∧ (evaluate input).reason = .granted) ∧
    (¬(input.role = .admin ∨ input.isOwner = true) →
      (evaluate input).allowed = false ∧ (evaluate input).reason = .notPermitted) := by
  grind [evaluate, hasPermission, blockedBy]

-- Rule 5: A locked document cannot be edited or deleted
theorem rule_5_a_locked_document_cannot_be_edited_or_deleted (input : SpecInput)
    (locked : input.documentState = .locked) :
    ((input.action = .edit ∨ input.action = .delete) → (evaluate input).allowed = false) ∧
    (input.isSuspended = false → (input.role = .admin ∨ input.isOwner = true) →
      ((input.action = .edit ∨ input.action = .delete) →
        (evaluate input).reason = .documentLocked) ∧
      (input.action = .share →
        (evaluate input).allowed = true ∧ (evaluate input).reason = .granted)) ∧
    (input.isSuspended = false → input.role = .editor → input.action = .edit →
      (evaluate input).reason = .documentLocked) := by
  grind [evaluate, hasPermission, blockedBy]

-- Rule 6: An archived document cannot be edited or shared
theorem rule_6_an_archived_document_cannot_be_edited_or_shared (input : SpecInput)
    (archived : input.documentState = .archived) :
    ((input.action = .edit ∨ input.action = .share) → (evaluate input).allowed = false) ∧
    (input.isSuspended = false → (input.role = .admin ∨ input.isOwner = true) →
      ((input.action = .edit ∨ input.action = .share) →
        (evaluate input).reason = .documentArchived) ∧
      (input.action = .delete →
        (evaluate input).allowed = true ∧ (evaluate input).reason = .granted)) ∧
    (input.isSuspended = false → input.role = .editor → input.action = .edit →
      (evaluate input).reason = .documentArchived) := by
  grind [evaluate, hasPermission, blockedBy]

end Specs.IdentityPermissions
