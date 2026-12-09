# `vbm-mcp` Specification — MCP Client Profile (v0.1.0)

## 1. Scope and Purpose
`vbm-mcp` is a sans-I/O verified codec and client state machine for the **Model Context Protocol (MCP)**.
Following the VBM library design (`guidelines/library-design.md` and `ROADMAP.md`), `vbm-mcp` operates strictly on bytes and typed values:
- No I/O, no clock, no randomness, no allocator across the ABI.
- Time (ticks) and request identifiers are explicit inputs.
- Every limit is named and every refusal is a typed value (`McpError`).

## 2. Protocol Eras & Pinned Profile
MCP has evolved across dated revisions with a structural split between two eras:
1. **Legacy Lifecycle Era** (e.g., `2024-11-05`, `2025-03-26`, `2025-06-18`):
   - Connection-oriented lifecycle: `uninitialized -> initializing -> ready -> closed`.
   - Client sends `initialize` (with `protocolVersion`, `capabilities`, `clientInfo`), receives `InitializeResult`, then sends `notifications/initialized` before any tool/resource/prompt request.
   - At most one `initialize` per session; no operational request before `ready`.
2. **Modern Per-Request Era** (e.g., `2026-07-28`+):
   - Connection handshake removed; requests carry their `protocolVersion` (or follow `server/discover` capability discovery) and are accepted or refused independently.
   - Multi-round-trip input/elicitation loops are bounded by a named limit (`maxRoundTrips`).

The initial client profile pins:
- Supported protocol versions (ordered newest-first for negotiation):
  - `2026-07-28` (modern)
  - `2025-06-18` (legacy)
  - `2025-03-26` (legacy)
  - `2024-11-05` (legacy)
- Capabilities:
  - Client: `roots`, `sampling`, `elicitation` (boolean flags in profile v0.1.0).
  - Server: `tools`, `resources`, `prompts`, `logging`, `completions` (boolean flags in profile v0.1.0).
- Core client operations:
  - `initialize` / `notifications/initialized` (legacy era)
  - `server/discover` (modern era)
  - `tools/list`, `tools/call`
  - `resources/list`, `resources/read`
  - `prompts/list`, `prompts/get`
  - `notifications/cancelled`, `notifications/progress`
  - `ping`

## 3. Named Limits
All limits live in `ClientConfig` with explicit defaults:
- `maxPending : Nat := 64` — maximum concurrent in-flight JSON-RPC requests (forwarded to `VbmJsonrpc.PeerConfig`).
- `timeoutTicks : Nat := 100` — request timeout in ticks.
- `maxRoundTrips : Nat := 16` — maximum multi-round-trip continuations for a single logical request.
- `maxTools : Nat := 1024` — maximum advertised tools tracked per session.

## 4. Typed Refusals (`McpError`)
Every invalid transition, unsupported version, unadvertised capability, or malformed payload produces a typed `McpError`:
- `notInitialized` — operational request attempted in `uninitialized` or `initializing` phase (legacy era).
- `alreadyInitialized` — duplicate `initialize` attempted after leaving `uninitialized`.
- `sessionClosed` — any request/event attempted after `closed`.
- `unsupportedVersion (got : String)` — server returned or requested a version not in the pinned supported list.
- `missingCapability (cap : String)` — client attempted an operation (`tools/*`, `resources/*`, `prompts/*`) whose capability the server did not advertise.
- `roundTripLimitExceeded` — multi-round-trip loop exceeded `maxRoundTrips`.
- `rpcError (err : VbmJsonrpc.PeerError)` — underlying JSON-RPC peer table refusal (`tableFull`, `duplicateId`, `nullIdNotAllowed`, `unknownResponseId`).
- `codecError (err : VbmJsonrpc.CodecError)` — underlying JSON-RPC codec refusal.
- `invalidParams (reason : String)` — MCP-level field validation failure.

## 5. Transports (Scope in v0.1.0)
- **Stdio:** newline-delimited JSON-RPC framing via `VbmJsonrpc.Framing` (`splitLines` / `framePayload`).
- **Streamable HTTP / SSE:** `VbmMcp` depends on `vbm-sse` (`LeanSse`) for future HTTP+SSE response stream decoding; HTTP header/body rules wait for `vbm-http1`.

## 6. Properties to Prove (`VbmMcpProofs`)
1. **Version negotiation totality & soundness:** `negotiateVersion` returns `.some v` only if `v ∈ supportedVersions` and `v` is the highest mutually supported version (or server-selected version when in `supportedVersions`); unknown versions are refused.
2. **Legacy lifecycle gating:** In `legacy` era, `sendRequest` for any operational method (`tools/*`, `resources/*`, `prompts/*`) is refused with `.notInitialized` unless `phase == .ready`; `initialize` is refused with `.alreadyInitialized` once `phase != .uninitialized`; `close` is terminal (`.sessionClosed`).
3. **Capability gating:** Sending `tools/*`, `resources/*`, or `prompts/*` without the corresponding server capability set in `serverCaps` is refused with `.missingCapability`.
4. **Boundedness:** `peer.pending.length ≤ config.maxPending` is preserved across every `step`, and `roundTrips ≤ config.maxRoundTrips` is enforced.
