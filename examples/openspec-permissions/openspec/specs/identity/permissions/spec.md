# Document permissions

## Purpose

Decide whether an account may read, edit, delete or share a document in a team workspace, and give the reason, so that every page and every API (application programming interface) endpoint gives the same answer.

Several requirements can apply to one request. The first of these that applies gives the reason: the account is suspended, the account has no permission, the document is locked or archived. An account without permission therefore never learns that a document is locked or archived.

`@enum(role: viewer, editor, admin)`

`@enum(action: read, edit, delete, share)`

`@enum(documentState: open, locked, archived)`

`@enum(reason: granted, accountSuspended, notPermitted, documentLocked, documentArchived)`

## Requirements

### Requirement: A suspended account is always denied

The system SHALL deny every action of a suspended account with the reason accountSuspended, also when the account is an admin or owns the document.

#### Scenario: Suspended owner edits their own document

- **GIVEN** role is editor and action is edit and isOwner is true
- **AND** isSuspended is true and documentState is open
- **WHEN** the permission is checked
- **THEN** allowed is false and reason is accountSuspended

#### Scenario: Suspended admin reads a locked document

- **GIVEN** role is admin and action is read and isOwner is false
- **AND** isSuspended is true and documentState is locked
- **WHEN** the permission is checked
- **THEN** allowed is false and reason is accountSuspended

### Requirement: Every other account may read

The system SHALL allow an account that is not suspended to read any document, also when the document is locked or archived.

#### Scenario: Viewer reads an archived document

- **GIVEN** role is viewer and action is read and isOwner is false
- **AND** isSuspended is false and documentState is archived
- **WHEN** the permission is checked
- **THEN** allowed is true and reason is granted

### Requirement: Editing needs an editor, an admin or the owner

The system SHALL allow an account that is not suspended to edit an open document when the account is an editor, is an admin or owns the document. The system SHALL deny any other account that is not suspended with the reason notPermitted, whatever the state of the document.

#### Scenario: Viewer edits their own document

- **GIVEN** role is viewer and action is edit and isOwner is true
- **AND** isSuspended is false and documentState is open
- **WHEN** the permission is checked
- **THEN** allowed is true and reason is granted

#### Scenario: Viewer edits a locked document of someone else

- **GIVEN** role is viewer and action is edit and isOwner is false
- **AND** isSuspended is false and documentState is locked
- **WHEN** the permission is checked
- **THEN** allowed is false and reason is notPermitted

### Requirement: Deleting and sharing need an admin or the owner

The system SHALL allow an account that is not suspended to delete or share an open document when the account is an admin or owns the document. The system SHALL deny any other account that is not suspended with the reason notPermitted, whatever the state of the document.

#### Scenario: Owner deletes their own document

- **GIVEN** role is editor and action is delete and isOwner is true
- **AND** isSuspended is false and documentState is open
- **WHEN** the permission is checked
- **THEN** allowed is true and reason is granted

#### Scenario: Editor shares a document of someone else

- **GIVEN** role is editor and action is share and isOwner is false
- **AND** isSuspended is false and documentState is open
- **WHEN** the permission is checked
- **THEN** allowed is false and reason is notPermitted

### Requirement: A locked document cannot be edited or deleted

The system SHALL deny every edit and every deletion of a locked document. The reason SHALL be documentLocked when the account is not suspended and has permission for the action. An admin or the owner who is not suspended SHALL still be allowed to share a locked document.

#### Scenario: Admin deletes a locked document

- **GIVEN** role is admin and action is delete and isOwner is false
- **AND** isSuspended is false and documentState is locked
- **WHEN** the permission is checked
- **THEN** allowed is false and reason is documentLocked

#### Scenario: Owner shares a locked document

- **GIVEN** role is viewer and action is share and isOwner is true
- **AND** isSuspended is false and documentState is locked
- **WHEN** the permission is checked
- **THEN** allowed is true and reason is granted

### Requirement: An archived document cannot be edited or shared

The system SHALL deny every edit and every share of an archived document. The reason SHALL be documentArchived when the account is not suspended and has permission for the action. An admin or the owner who is not suspended SHALL still be allowed to delete an archived document.

#### Scenario: Owner edits an archived document

- **GIVEN** role is editor and action is edit and isOwner is true
- **AND** isSuspended is false and documentState is archived
- **WHEN** the permission is checked
- **THEN** allowed is false and reason is documentArchived

#### Scenario: Admin deletes an archived document

- **GIVEN** role is admin and action is delete and isOwner is false
- **AND** isSuspended is false and documentState is archived
- **WHEN** the permission is checked
- **THEN** allowed is true and reason is granted
