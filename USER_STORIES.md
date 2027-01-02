# VBM user stories and acceptance scorecard

[Mission](MISSION.md) · Initial maintainer assessment at `9dd238f`. Source and recorded observations only; prior proposals were visible, not an independent audit. No consumer or production runs repeated.

## Failed cases and reliance limits

**L1-map:** changing the area map should invalidate affected evidence. The [recorded counterexample](guidelines/correspondence.md#divergence-when-the-area-map-itself-moves) reused all five verdicts. `441082a` and the `21c23d0` upgrade address that case. Do not infer planner equivalence or all-fresh execution. The lander maintainer should replay both controls on each candidate judge. No other unobserved control below is counted as a failure.

| Objective | Satisfied | Partial | Missing | Unverified | Deferred | Total |
|---|---:|---:|---:|---:|---:|---:|
| VBM-P0 | 0 | 1 | 0 | 2 | 0 | 3 |
| VBM-LANDING | 0 | 1 | 0 | 2 | 0 | 3 |
| Total | 0 | 2 | 0 | 4 | 0 | 6 |

Each result has one epic and one stable story. For each named revision the target is the complete journey including controls. Partial means an observed subset; Unverified means no direct observation of the decisive boundary, not absent functionality. VBM maintainers record the artifact, caller, inputs, expected and observed effects and limitations with the beneficiary before accepting or revising a verdict. No aggregate rate inferred.

## VBM-P0

### F1 Independent adoption — Change a pin safely

**VBM-F1 · Partial.** As a downstream maintainer I can use ranking without the producer's infrastructure. A clean consumer must verify and build `vbm-rank/v0.3.0`, demonstrate relative cuts including ties, reject a mismatched artifact and restore the compatible batching operation on `v0.2.0`. The release resolves to `9dd238f`; downstream pin reported at `c67d549`. Pinning alone leaves build, behavior and rollback open.

### F2 Correspondence — Challenge a decision

**VBM-F2 · Unverified.** As an auditor I can explain why a review changed state. Trace the claim, definition, generated artifact, caller and assumptions to recipient readback. A complete bound review advances once; an incomplete batch or receipt for another review leaves state unchanged. `2c96b3a` records binding and `ae2ee81` release preparation, not observed recipient effects.

### F3 Reproducible contribution — Submit evidence for review

**VBM-F3 · Unverified.** As a contributor I can release a registered component an independent reviewer can evaluate. From a clean pin the reviewer reproduces declared findings, sees unsupported measures explicitly marked and detects a planted failing control. The [submission contract](scorecard/SPEC.md) and cards do not demonstrate that independent replay.

## VBM-LANDING

### L1 Correct selection — Explain what ran

**VBM-L1 · Partial.** As a maintainer I can distinguish executed steps from carried verdicts after a base move. Compare the production execution trace with required checks: dependent changes rerun affected work, unrelated changes preserve only eligible evidence, and judge changes invalidate stale results. L1-map above covers specific inputs, not the full trace.

### L2 Recipient truth — Recover a landing

**VBM-L2 · Unverified.** As a publisher I can recover after losing an acknowledgment. Git must show exactly one update of the intended ref to the validated tree after retry, none for a refused candidate, and agreement with the recovery record. `aec7212` concerns classification and attribution; it is not a Git observation.

### L3 Independent distribution — Replace the judge safely

**VBM-L3 · Unverified.** As a consumer without Lean I can verify a signed upgrade and return to a historical pin. The accepted judge must check its successor, refuse a weakened candidate and leave even a passing replacement inactive until separately authorized. The vendored upgrade at `21c23d0` does not demonstrate that sequence or recovery.

## Reconciliation and stop

The [historical plans](docs/plans) supply engineering context, not acceptance: I-17 scoring → F3; I-18 protocol components → F1; I-19 toolchain migration → F3; I-20 ranking, chunking and storage → F1; I-21 proof hygiene → F2. The old 17/17 measurement is historical. The [registry](README.md#registry) describes inventory, not current score coverage.

First evidence request: the ranking consumer and VBM release maintainer should review an existing clean build and behavior record for F1, then check refusal and rollback. Stop at the first missing observation. No assignments implied. Keep speed separate from assurance; economics stays paused absent a measured blocker. Verify production decisions before considering source consolidation.
