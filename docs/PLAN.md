# VBM Family Hub — Plan of Record

This document is the active, priority-ordered plan of record for the VBM family hub.
All autonomous waves and manual work follow this order until each priority is closed.

## Priority 1 — Finish `scripts/score` Part 3 (Score All 17 Libraries)
- Complete Part 3 of the `score` command so all 17 `lib/vbm-*` libraries are scored deterministically from the tree, build, and git history, emitting their manifests and cards.
- Closes open GitHub issue **#6** (registry live entry requires manifest; unscored libraries have none).
- Regenerate `README.md` registry table (`scorecard/registry-table --write README.md`) with zero drift.

## Priority 2 — Registry & Process Hygiene (Issues #1, #2, #3)
- **Issue #1:** Add a gate that recomputes `depends_on` from `.land/pins.lock` and verifies it matches the registry entry (fail-closed on drift).
- **Issue #2:** Ensure released tags for `vbm-json`, `vbm-sse`, and `vbm-llm` carry `https` lock URLs (close once verified against current `v0.2.x` releases).
- **Issue #3:** Reconcile the contradiction between guidelines/skills and `scorecard/DECISIONS.md` 19–20 on whether gates still require a negative self-test.

## Priority 3 — Lean 4.35.0 `module` Hygiene Across All 17 Libraries
- Opt the `lib/vbm-*` Lean 4.35.0 modules into `module` on line 1 with `@[expose] public section ... end` for exported definitions/theorems (keeping proof terms in `.olean.private`), starting with the foundational high-fan-in libraries (`vbm-simd`, `vbm-json`, `vbm-llm`, `vbm-work`, `vbm-journal`, `vbm-context`, `vbm-orchestrator`, `vbm-dispatcher`).
- Directly cuts downstream Lean RAM usage (~50%+ smaller public `.olean`s) and rebuild wall time across every downstream Lean 4 consumer (and external VBM adopters).

## Priority 4 — Next Planned Libraries (`ROADMAP.md`)
- After Priorities 1–3 are landed and verified, build the next sans-I/O protocol & runtime libraries in dependency order from `ROADMAP.md`:
  1. Mature **`vbm-rt`** (freestanding C/WASM runtime shim & ABI generators).
  2. **`vbm-http1`**, **`vbm-jsonrpc`**, **`vbm-mcp`**, and **`vbm-acp`**.
