import Lake
open System Lake DSL

package «vbm-acp» where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

/-- Verified JSON codec, vendored at ../vbm-json. -/
require «vbm-json» from "../vbm-json"

/-- Verified JSON-RPC 2.0 codec and peer machine, vendored at ../vbm-jsonrpc. -/
require «vbm-jsonrpc» from "../vbm-jsonrpc"

/-- The library: ACP core profile, types, and sans-I/O session state machine. Imports `Init`, `LeanJson`, `VbmJsonrpc`, and itself only. -/
@[default_target]
lean_lib VbmAcp where
  globs := #[.andSubmodules `VbmAcp]

/-- The landing tool's Lean modules (obligation ledger vocabulary and reach walk), shared with the hub. -/
require «land-ledger» from "../../.land/tool/lean"

/-- The proofs: may import `Std` and `Lean`; NEVER linked (nothing in `VbmAcp` may import it). -/
lean_lib VbmAcpProofs where
  globs := #[.andSubmodules `VbmAcpProofs]

/-- The vector checker: exercises ACP core profile transitions and refusals. Not part of any export. -/
lean_exe «vbm-acp-vectors» where
  srcDir := "vectors"
  root := `Main
