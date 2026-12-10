# Changelog

## 0.1.0

- Initial incubating release of `vbm-jsonrpc`: JSON-RPC 2.0 (2010-03-26) codec, newline-delimited framing, and sans-I/O bounded peer state machine in Lean 4 (`Init` + `LeanJson` only).
- Machine-checked proofs (`VbmJsonrpcProofs`): error-code round-trips and reserved-range checks, codec refusals and `Message` round-trip, newline-delimited framing split/frame properties, and peer bounded-table / ID-discipline invariants with non-vacuity witnesses.
- Specification vector suite (`vbm-jsonrpc-vectors`) covering JSON-RPC 2.0 §7 examples and refusal cases.
