import VbmMcpProofs.Client
import VbmMcpProofs.ClientGating
import VbmMcpProofs.Framing
import LandLedger
/-! # The obligation ledger for `vbm-mcp` -/

open Land.Ledger

def ledger : List Obligation := [
  O "mcp-spec-fidelity" (.limit "MCP dated specification prose fidelity (legacy lifecycle and 2026-07-28 per-request profile) is checked by review against the pinned schema and spec; no machine decides prose fidelity"),
  O "version-negotiation-sound" (.proved [
    ``VbmMcpProofs.negotiateVersion_sound,
    ``VbmMcpProofs.classifyVersion_modern_iff,
    ``VbmMcpProofs.negotiateVersion_supported_complete,
    ``VbmMcpProofs.recvInitializeResult_unsupported_refused
  ]),
  O "lifecycle-and-capability-gating" (.proved [
    ``VbmMcpProofs.step_closed_refused,
    ``VbmMcpProofs.close_transitions_to_closed,
    ``VbmMcpProofs.sendInitialize_transitions_to_initializing,
    ``VbmMcpProofs.recvInitializeResult_not_initializing_refused,
    ``VbmMcpProofs.recvInitializeResult_transitions_to_ready,
    ``VbmMcpProofs.sendRequest_closed_refused,
    ``VbmMcpProofs.sendRequest_uninitialized_refused,
    ``VbmMcpProofs.sendRequest_legacy_not_ready_refused,
    ``VbmMcpProofs.sendRequest_initialize_refused,
    ``VbmMcpProofs.sendInitialize_already_refused,
    ``VbmMcpProofs.sendRequest_missing_capability,
    ``VbmMcpProofs.sendRequest_permitted_succeeds,
    ``VbmMcpProofs.sendRequest_phase_preserved,
    ``VbmMcpProofs.sendRequest_missing_tools_cap,
    ``VbmMcpProofs.sendRequest_missing_toolsList_cap,
    ``VbmMcpProofs.sendRequest_missing_resourcesList_cap,
    ``VbmMcpProofs.sendRequest_missing_resourcesRead_cap,
    ``VbmMcpProofs.sendRequest_missing_promptsList_cap,
    ``VbmMcpProofs.sendRequest_missing_promptsGet_cap
  ]),
  O "modern-era-per-request-profile" (.proved [
    ``VbmMcpProofs.modern_init_is_ready,
    ``VbmMcpProofs.modern_ping_succeeds,
    ``VbmMcpProofs.modern_initialize_refused
  ]),
  O "transport-framing-bridges" (.proved [
    ``VbmMcpProofs.splitStdioFrames_empty,
    ``VbmMcpProofs.splitStdioFrames_torn_refused,
    ``VbmMcpProofs.splitStdioFrames_single_line,
    ``VbmMcpProofs.frameStdioPayload_data,
    ``VbmMcpProofs.parseSseEvents_eq_parse,
    ``VbmMcpProofs.parseSseEvents_empty
  ]),
  O "client-bounded-pending-and-roundtrips" (.proved [
    ``VbmMcpProofs.advanceRoundTrip_increments,
    ``VbmMcpProofs.resetRoundTrip_zeroes,
    ``VbmMcpProofs.advanceRoundTrip_limit_refused,
    ``VbmMcpProofs.step_peer_bounded,
    ``VbmMcpProofs.step_roundTrips_bounded
  ])
]
