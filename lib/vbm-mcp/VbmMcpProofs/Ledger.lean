import VbmMcpProofs.Client
import VbmMcpProofs.Framing
import LandLedger
/-! # The obligation ledger for `vbm-mcp` -/

open Land.Ledger

def ledger : List Obligation := [
  O "mcp-spec-fidelity" (.limit "MCP dated specification prose fidelity (legacy lifecycle and 2026-07-28 per-request profile) is checked by review against the pinned schema and spec; no machine decides prose fidelity"),
  O "version-negotiation-sound" (.proved [
    ``VbmMcpProofs.negotiateVersion_sound,
    ``VbmMcpProofs.recvInitializeResult_unsupported_refused
  ]),
  O "lifecycle-and-capability-gating" (.proved [
    ``VbmMcpProofs.sendRequest_closed_refused,
    ``VbmMcpProofs.sendRequest_uninitialized_refused,
    ``VbmMcpProofs.sendInitialize_already_refused,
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
    ``VbmMcpProofs.advanceRoundTrip_limit_refused,
    ``VbmMcpProofs.step_peer_bounded,
    ``VbmMcpProofs.step_roundTrips_bounded
  ])
]
