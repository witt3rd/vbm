# Changelog

## 0.1.0

- Initial incubating release of `vbm-mcp`: Model Context Protocol (MCP) client profile specification (`docs/spec.md`), Lean 4 `module` implementation (`VbmMcp.Types`, `VbmMcp.Client`, `VbmMcp.Framing`) over `vbm-jsonrpc`, `vbm-json`, and `vbm-sse`.
- Machine-checked proofs (`VbmMcpProofs`): version negotiation soundness, legacy lifecycle and server capability gating, modern `2026-07-28` per-request profile, stdio/SSE framing bridges, and bounded pending-request and round-trip invariants with non-vacuity witnesses (5/5 non-limit ledger claims proved).
- Vector suite (`vbm-mcp-vectors` and `vectors/golden.json`) covering legacy handshake, capability gating, modern era round-trip limits, terminal close, and version negotiation refusals.
