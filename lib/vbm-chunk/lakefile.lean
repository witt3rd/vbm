import Lake
open System Lake DSL

package «vbm-chunk» where
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`autoImplicit, false⟩]

/-- The library: specification and code, one Lean core. Imports `Init` and itself only (checked by Tier 1). No dependency. -/
@[default_target]
lean_lib VbmChunk where
  globs := #[.andSubmodules `VbmChunk]

/-- The proofs: may import `Std` and `Lean`; NEVER linked (nothing in `VbmChunk` may import it). -/
lean_lib VbmChunkProofs where
  globs := #[.andSubmodules `VbmChunkProofs]

/-- The landing tool's Lean modules (the obligation-ledger vocabulary and the reach walk, `land-lean ledger`). -/
require «land-ledger» from "../../.land/tool/lean"
