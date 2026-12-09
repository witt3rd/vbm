# `vbm-acp` Specification — ACP Core Profile (v0.1.0)

## 1. Scope and Purpose
`vbm-acp` is a sans-I/O verified codec and session state machine for the **Agent Client Protocol (ACP)** over JSON-RPC 2.0 (`vbm-jsonrpc`).
Following the VBM library design (`guidelines/library-design.md` and `ROADMAP.md`), `vbm-acp` operates strictly on bytes and typed values:
- No I/O, no clock, no randomness, no allocator across the ABI.
- Time (ticks) and request identifiers are explicit inputs.
- Every limit is named and every refusal is a typed value (`AcpError`).

## 2. Protocol Versions & Pinned Core Profile
ACP has a stable v1 profile and a v2 draft profile:
1. **Supported protocol versions** (ordered newest-first for negotiation):
   - `2` (ACP v2 draft)
   - `1` (ACP v1 stable)
2. **Lifecycle phases** (`SessionPhase`):
   - `uninitialized -> initializing -> initialized -> sessionReady -> closed`
   - `initialize` is allowed only in `uninitialized`.
   - `session/new` (or `session/load`) is allowed only after `initialized` (or `sessionReady`).
   - Operational turn requests (`session/prompt`) are allowed only in `sessionReady`, with at most `maxInFlightPrompts` (default `1` in v1) active prompt turns per session.
   - `session/cancel` cancels an active prompt turn and clears the in-flight prompt slot (or transitions to `cancelled` within bounded steps).
   - `session/request_permission` requires an active prompt turn; every permission request is tracked in a bounded list and must be answered before or when the turn completes/cancels.
   - `close` is terminal (`closed` refuses all subsequent operations with `.sessionClosed`).

## 3. Named Limits
All limits live in `AcpConfig` with explicit defaults:
- `maxPending : Nat := 64` — maximum concurrent in-flight JSON-RPC requests (forwarded to `VbmJsonrpc.PeerConfig`).
- `timeoutTicks : Nat := 100` — request timeout in ticks.
- `maxSessions : Nat := 16` — maximum active sessions tracked in the core profile.
- `maxInFlightPrompts : Nat := 1` — maximum concurrent prompt turns per session (v1 profile: `1`).
- `maxPendingPermissions : Nat := 16` — maximum outstanding permission requests per session.

## 4. Typed Refusals (`AcpError`)
Every invalid transition, unsupported version, duplicate/unknown session, or malformed payload produces a typed `AcpError`:
- `notInitialized` — `session/new` or `session/prompt` attempted before `initialize` completes.
- `alreadyInitialized` — duplicate `initialize` attempted after leaving `uninitialized`.
- `sessionNotReady` — `session/prompt` or `session/request_permission` attempted before a session is ready.
- `sessionClosed` — any request/event attempted after `closed`.
- `unsupportedVersion (got : Nat)` — negotiated or offered version is not in `supportedVersions`.
- `promptAlreadyInFlight` — `session/prompt` attempted while `inFlightPrompts ≥ config.maxInFlightPrompts`.
- `noActivePrompt` — `session/cancel`, `promptComplete`, or `requestPermission` attempted when no prompt turn is active.
- `permissionLimitExceeded` — `requestPermission` attempted when `pendingPermissions.length ≥ config.maxPendingPermissions`.
- `unknownPermissionId (id : VbmJsonrpc.RpcId)` — `answerPermission` for an unknown permission request id.
- `unresolvedPermissions` — `promptComplete` attempted while permission requests remain unanswered.
- `rpcError (err : VbmJsonrpc.PeerError)` — underlying JSON-RPC peer table refusal.
- `codecError (err : VbmJsonrpc.CodecError)` — underlying JSON-RPC codec refusal.

## 5. Transports (Scope in v0.1.0)
- **Stdio:** newline-delimited JSON-RPC framing via `VbmJsonrpc.Framing` (`splitLines` / `framePayload`), exposed through `VbmAcp.Framing`.

## 6. Properties to Prove (`VbmAcpProofs`)
1. **Version negotiation totality & soundness:** `negotiateVersion` returns `some v` only if `v ∈ supportedVersions`; unsupported versions return `none`.
2. **Lifecycle & prompt-turn gating:**
   - `closed` is terminal (`step` in `.closed` returns `.error .sessionClosed`).
   - `sendPrompt` before `sessionReady` is refused (`notInitialized` or `sessionNotReady`).
   - `sendInitialize` after `uninitialized` is refused (`alreadyInitialized`).
   - `sendPrompt` when `inFlightPrompts ≥ config.maxInFlightPrompts` is refused (`promptAlreadyInFlight`).
3. **Cancel & permission invariants:**
   - `cancelPrompt` clears `inFlightPrompts` to `0` and clears `pendingPermissions` to `[]`.
   - `promptComplete` with non-empty `pendingPermissions` is refused (`unresolvedPermissions`).
4. **Boundedness:** `peer.pending.length ≤ config.maxPending`, `inFlightPrompts ≤ config.maxInFlightPrompts`, and `pendingPermissions.length ≤ config.maxPendingPermissions` are preserved across every `step`.
