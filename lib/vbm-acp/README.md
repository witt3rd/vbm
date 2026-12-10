# vbm-acp

A verified bare-metal Agent Client Protocol (ACP) core profile, stdio framing bridge, and sans-I/O session state machine written in Lean 4 on top of `vbm-jsonrpc` and `vbm-json`.

> **Status: incubating (v0.1.0).** Built from source inside the `vbm` family hub (`lib/vbm-acp`).

## Modules

- `VbmAcp.Types`: pinned `supportedVersions` (`[2, 1]`), `negotiateVersion`, `ClientCapabilities`, `AgentCapabilities`, `SessionPhase`, `AcpConfig` named limits (`maxPending`, `timeoutTicks`, `maxSessions`, `maxInFlightPrompts`, `maxPendingPermissions`), `AcpMethod`, `StopReason`, and typed `AcpError` refusals.
- `VbmAcp.Session`: sans-I/O session state machine (`AcpState`, `AcpEvent`, `AcpEffect`, `removePermissionId`, `step`) enforcing lifecycle gating (`uninitialized -> initializing -> initialized -> sessionReady -> closed`), bounded concurrent prompt turns (`maxInFlightPrompts`), bounded pending permission requests (`maxPendingPermissions`), permission resolution before `promptComplete`, `cancelPrompt` cleanup, and bounded pending JSON-RPC requests via `VbmJsonrpc.Peer`.
- `VbmAcp.Framing`: stdio newline-delimited JSON-RPC framing bridge (`splitStdioFrames`, `frameStdioPayload`) via `VbmJsonrpc.Framing`.

## What is proved

Only claims marked `proved` in [`docs/proof-ledger.md`](docs/proof-ledger.md) are verified by Lean's kernel (5 proved, 1 review limit):

- **Stdio framing bridge** (`VbmAcpProofs.Framing`): `splitStdioFrames_empty`, `splitStdioFrames_torn_refused`, and `frameStdioPayload_data`.
- **Version negotiation** (`VbmAcpProofs.Session`): `negotiateVersion_sound` and `negotiateVersion_unsupported`.
- **Lifecycle and prompt gating** (`VbmAcpProofs.Session`, `VbmAcpProofs.SessionTransitions`): terminal `closed` state, `sendInitialize`, `openSession`, `sendPrompt` gating (`notInitialized`, `sessionNotReady`, `promptAlreadyInFlight`), and `requestPermission_limit_refused`.
- **Cancel and permission invariants** (`VbmAcpProofs.Session`, `VbmAcpProofs.SessionTransitions`): `promptComplete_unresolved_refused`, `promptComplete_decrements`, `cancelPrompt_clears`, and `answerPermission` closed/unknown/success transitions.
- **Boundedness** (`VbmAcpProofs.SessionBounds`, `VbmAcpProofs.SessionTurnBounds`): `step_peer_bounded`, `step_inFlight_bounded`, and `step_permissions_bounded` preserved across every transition.

## Documentation

- **Specification:** [`docs/spec.md`](docs/spec.md)
- **Proof ledger:** [`docs/proof-ledger.md`](docs/proof-ledger.md)
- **Trust ledger:** [`docs/trust-ledger.md`](docs/trust-ledger.md)

## Build and test

```sh
mise exec -- scripts/tier1.sh
```

`scripts/tier1.sh` runs the forbidden-construct scan, import-isolation scan, pipefail lint, zero-warning build, axiom audit, trust ledger, proof recheck, obligation ledger, and `vbm-acp-vectors` (`vectors/Main.lean` + `vectors/golden.json`).

## Licence

Apache-2.0: [`LICENSE`](LICENSE), [`NOTICE`](NOTICE).
