# vbm-jsonrpc

A JSON-RPC 2.0 (2010-03-26) codec, newline-delimited framing layer, and sans-I/O bounded peer state machine written in Lean 4 on top of `vbm-json` (`LeanJson`).

> **Status: incubating.** Built from source inside the `vbm` family hub (`lib/vbm-jsonrpc`).

## Modules

- `VbmJsonrpc.Types`: core JSON-RPC 2.0 types (`RpcId`, `Params`, `ErrorCode`, `RpcError`, `Request`, `Notification`, `Response`, `Message`, `Payload`, `CodecError`).
- `VbmJsonrpc.Wire`: `LeanJson.Value` field lookup (`lookupOpt`) and exact integer/number conversion (`numberToInt?`, `intToNumber`).
- `VbmJsonrpc.Codec`: total classification, decoding, and encoding (`decodeMessage`, `encodeMessage`, `decodePayload`, `encodePayload`, `decodeBytes`, `encodeBytes`).
- `VbmJsonrpc.Framing`: stdio newline-delimited framing (`splitLines`, `stripTrailingCr`, `framePayload`) rejecting torn final lines and stripping optional CR before LF.
- `VbmJsonrpc.Peer`: sans-I/O bounded peer state machine (`Peer`, `PeerConfig`, `PeerEvent`, `PeerEffect`, `step`) enforcing `maxPending`, duplicate-ID rejection, `null` ID refusal, cancellation, and tick-based timeouts.

## What is proved

Only claims marked `proved` in [`docs/proof-ledger.md`](docs/proof-ledger.md) are verified by Lean's kernel:

- **Error codes** (`VbmJsonrpcProofs.Codec`): round-trip of all five standard error codes and reserved-range checks.
- **Codec refusals & round-trip** (`VbmJsonrpcProofs.Wire`, `VbmJsonrpcProofs.Codec`): refusal of non-objects, empty batches, missing/bad `"jsonrpc"` version, and `decodeMessage (encodeMessage msg) = .ok msg` for all requests, notifications, and responses.
- **Framing** (`VbmJsonrpcProofs.Framing`): CR stripping, empty input, torn-line refusal, single-line splitting, blank-line skipping, and `framePayload` trailing LF.
- **Peer** (`VbmJsonrpcProofs.Peer`): `null` ID refusal, full-table refusal, duplicate-ID refusal, and `step_bounded` (`pending.length ≤ maxPending` preserved across every transition), with non-vacuity witnesses.

## Build and test

```sh
scripts/tier1.sh
```

`scripts/tier1.sh` runs the forbidden-construct scan, import-isolation scan, pipefail lint, zero-warning build, axiom audit, trust ledger, proof recheck, obligation ledger, and `vbm-jsonrpc-vectors` specification examples.

## Licence

Apache-2.0: [`LICENSE`](LICENSE), [`NOTICE`](NOTICE).
