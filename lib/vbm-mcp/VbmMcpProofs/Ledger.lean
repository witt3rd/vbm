import VbmMcpProofs.Client
import LandLedger
/-! # The obligation ledger for `vbm-mcp` -/

open Land.Ledger

def ledger : List Obligation := [
  O "mcp-spec-fidelity" (.limit "MCP dated specification prose fidelity (legacy lifecycle and 2026-07-28 per-request profile) is checked by review against the pinned schema and spec; no machine decides prose fidelity"),
  O "version-negotiation-sound" (.proved [
    ``VbmMcpProofs.negotiateVersion_sound
  ]),
  O "lifecycle-and-capability-gating" (.proved [
    ``VbmMcpProofs.sendRequest_closed_refused,
    ``VbmMcpProofs.sendRequest_uninitialized_refused,
    ``VbmMcpProofs.sendInitialize_already_refused,
    ``VbmMcpProofs.sendRequest_missing_tools_cap
  ]),
  O "client-bounded-pending-and-roundtrips" (.proved [
    ``VbmMcpProofs.advanceRoundTrip_limit_refused,
    ``VbmMcpProofs.step_peer_bounded,
    ``VbmMcpProofs.step_roundTrips_bounded
  ])
]
