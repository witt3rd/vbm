# Changelog

## 0.1.0

- Initial incubating release of `vbm-acp`: Agent Client Protocol (ACP) core profile specification (`docs/spec.md`), Lean 4 `module` implementation (`VbmAcp.Types`, `VbmAcp.Session`, `VbmAcp.Framing`) over `vbm-jsonrpc` and `vbm-json`.
- Machine-checked proofs (`VbmAcpProofs`): stdio framing bridge, version negotiation soundness, lifecycle and prompt-turn gating, cancel and permission-resolution invariants, and bounded pending/prompt/permission invariants with non-vacuity witnesses (5/5 non-limit ledger claims proved).
- Vector suite (`vbm-acp-vectors` and `vectors/golden.json`) covering initialization, session opening, prompt-turn concurrency limits, permission resolution, cancellation, terminal close, and version negotiation refusals.
