import VbmDocstore.Types
import LandLedger

/-! # The obligation ledger for `vbm-docstore`

Claims are tracked here and checked by `land-lean ledger`.
Initial scaffold records the spec-level limits until Delta and Store proofs land. -/

open Land.Ledger

def ledger : List Obligation := [
  O "reverse-delta-invertible" (.limit "Pending VbmDocstore.Delta implementation and invertibility proof"),
  O "digest-integrity" (.limit "Pending VbmDocstore.Delta SHA-256 verification proof"),
  O "cas-conflict-safety" (.limit "Pending VbmDocstore.Store CAS expected_rev transition proof"),
  O "history-monotonicity" (.limit "Pending VbmDocstore.Store history monotonicity and non-interference proof")
]
