import Lake
open System Lake DSL

package «vbm-jsonrpc» where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

/-- The verified JSON codec, vendored at ../vbm-json (whose own dependency vbm-simd is at ../vbm-simd). -/
require «vbm-json» from "../vbm-json"

/-- The library: JSON-RPC 2.0 framing, codec, and session state machine. Imports `Init`, `LeanJson`, and itself only (checked by Tier 1). -/
@[default_target]
lean_lib VbmJsonrpc where
  globs := #[.andSubmodules `VbmJsonrpc]

/-- The landing tool's Lean modules (obligation ledger vocabulary and reach walk), shared with the hub. -/
require «land-ledger» from "../../.land/tool/lean"

/-- The proofs: may import `Std` and `Lean`; NEVER linked (nothing in `VbmJsonrpc` may import it). -/
lean_lib VbmJsonrpcProofs where
  globs := #[.andSubmodules `VbmJsonrpcProofs]

/-- The vector checker: decodes and encodes JSON-RPC 2.0 specification examples and checks round-trips. Not part of any export. -/
lean_exe «vbm-jsonrpc-vectors» where
  srcDir := "vectors"
  root := `Main
