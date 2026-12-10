# vbm-mcp

A verified bare-metal Model Context Protocol (MCP) client profile, transport framing bridge, and sans-I/O state machine written in Lean 4 on top of `vbm-jsonrpc`, `vbm-json`, and `vbm-sse`.

> **Status: incubating (v0.1.0).** Built from source inside the `vbm` family hub (`lib/vbm-mcp`).

## Modules

- `VbmMcp.Types`: dual-era protocol types (`ProtocolEra` for `legacy` and `modern`), pinned `supportedVersions` (`2026-07-28`, `2025-06-18`, `2025-03-26`, `2024-11-05`), `classifyVersion`, `negotiateVersion`, `ClientCapabilities`, `ServerCapabilities`, `SessionPhase`, `ClientConfig` named limits, `McpMethod`, and typed `McpError` refusals.
- `VbmMcp.Client`: sans-I/O client state machine (`ClientState`, `ClientEvent`, `ClientEffect`, `hasCapabilityFor`, `step`) enforcing legacy lifecycle gating (`uninitialized -> initializing -> ready -> closed`), modern per-request stateless mode (`2026-07-28`), server capability gating (`tools/*`, `resources/*`, `prompts/*`), bounded pending JSON-RPC requests via `VbmJsonrpc.Peer`, and bounded multi-round-trip continuations (`maxRoundTrips`).
- `VbmMcp.Framing`: stdio newline-delimited JSON-RPC framing (`splitStdioFrames`, `frameStdioPayload`) via `VbmJsonrpc.Framing` and SSE response stream parsing (`parseSseEvents`) via `LeanSse.parse`.

## What is proved

Only claims marked `proved` in [`docs/proof-ledger.md`](docs/proof-ledger.md) are verified by Lean's kernel (5 proved, 1 review limit):

- **Version negotiation** (`VbmMcpProofs.Client`, `VbmMcpProofs.ClientGating`): `negotiateVersion_sound`, `classifyVersion_modern_iff`, `negotiateVersion_supported_complete`, and refusal of unsupported versions in `recvInitializeResult`.
- **Lifecycle and capability gating** (`VbmMcpProofs.Client`, `VbmMcpProofs.ClientGating`): terminal `closed` state, `initialize` transitions and duplicate refusal, legacy `notInitialized` gating, and `missingCapability` refusal across `tools/*`, `resources/*`, and `prompts/*`, with non-vacuity witnesses.
- **Modern era profile** (`VbmMcpProofs.ClientGating`): `modern_init_is_ready`, `modern_ping_succeeds`, `modern_initialize_refused`.
- **Transport framing bridges** (`VbmMcpProofs.Framing`): empty/torn-line/single-line stdio splitting, trailing-LF framing, and `parseSseEvents_eq_parse`.
- **Boundedness** (`VbmMcpProofs.Client`): `step_peer_bounded` (`peer.pending.length <= config.maxPending`) and `step_roundTrips_bounded` (`roundTrips <= config.maxRoundTrips`) preserved across every transition.

## Documentation

- **Specification:** [`docs/spec.md`](docs/spec.md)
- **Proof ledger:** [`docs/proof-ledger.md`](docs/proof-ledger.md)
- **Trust ledger:** [`docs/trust-ledger.md`](docs/trust-ledger.md)

## Build and test

```sh
mise exec -- scripts/tier1.sh
```

`scripts/tier1.sh` runs the forbidden-construct scan, import-isolation scan, pipefail lint, zero-warning build, axiom audit, trust ledger, proof recheck, obligation ledger, and `vbm-mcp-vectors` (`vectors/Main.lean` + `vectors/golden.json`).

## Licence

Apache-2.0: [`LICENSE`](LICENSE), [`NOTICE`](NOTICE).
