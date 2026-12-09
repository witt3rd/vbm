import Lake
open System Lake DSL

package «vbm-mcp» where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

/-- Verified JSON codec, vendored at ../vbm-json. -/
require «vbm-json» from "../vbm-json"

/-- Verified JSON-RPC 2.0 codec and peer machine, vendored at ../vbm-jsonrpc. -/
require «vbm-jsonrpc» from "../vbm-jsonrpc"

/-- Verified Server-Sent Events parser, vendored at ../vbm-sse. -/
require «vbm-sse» from "../vbm-sse"

/-- The library: MCP client profile, types, and sans-I/O state machine. Imports `Init`, `LeanJson`, `VbmJsonrpc`, `LeanSse`, and itself only. -/
@[default_target]
lean_lib VbmMcp where
  globs := #[.andSubmodules `VbmMcp]

/-- The landing tool's Lean modules (obligation ledger vocabulary and reach walk), shared with the hub. -/
require «land-ledger» from "../../.land/tool/lean"

/-- The proofs: may import `Std` and `Lean`; NEVER linked (nothing in `VbmMcp` may import it). -/
lean_lib VbmMcpProofs where
  globs := #[.andSubmodules `VbmMcpProofs]

/-- The vector checker: exercises MCP client profile transitions and refusals. Not part of any export. -/
lean_exe «vbm-mcp-vectors» where
  srcDir := "vectors"
  root := `Main
