# Preserve meaning across boundaries

For a substantial investigation, specify objective, scope and exclusions, baseline, acceptance, rejection, inconclusive outcomes, justified resources, stopping condition, who can change the mission and where the result goes. Stop rather than silently expanding scope. This is not paperwork for routine edits.

## Can the representation answer the question?

Source: [Correspondence](https://github.com/witt3rd/correspondence), working draft 0.1, revision `5bb4501`. See [the discipline](https://github.com/witt3rd/correspondence/blob/5bb45019868d681e9eb9f4d8e328d906aa2fcf73/DISCIPLINE.md) for claim, warrant and boundary, [the foundations](https://github.com/witt3rd/correspondence/blob/5bb45019868d681e9eb9f4d8e328d906aa2fcf73/Correspondence/Foundations.lean) for C1–C4, [the finite checker](https://github.com/witt3rd/correspondence/blob/5bb45019868d681e9eb9f4d8e328d906aa2fcf73/Correspondence/Finite.lean) for C7 and [verification limits](https://github.com/witt3rd/correspondence/blob/5bb45019868d681e9eb9f4d8e328d906aa2fcf73/docs/STATUS.md). This is a source attribution, not a build dependency. The general discipline asks whether the reason for relying on a claim survives a transformation. Its mathematical core addresses a narrower question.

For a deterministic representation `f` and property `P` of original states, `representable_iff` says an exact predicate on the representation exists **if and only if** `f(a) = f(b)` implies `P(a) ↔ P(b)` for every pair. This is logical existence, not a claim about an efficient algorithm or the correctness of the deployed reader.

### Worked audit: does landed mean freshly checked?

At VBM `4194167`, inspect `.land/tool/bin/land-direct` (summary at line 88, already-present push at 193, validation selection at 372–375 and successful landing at 423). Compare two paths with the same candidate already or subsequently on main. Project the report to `(result, exit, validation)`:

| Path | Projection | Is the candidate on main at success? | Did this invocation run Tier 1? |
|---|---|---|---|
| Ordinary successful push after fresh Tier 1 | `landed, 0, absent` | Yes | Yes |
| Push requested for a tip already present | `landed, 0, absent` | Yes | No |

The projection suffices for the first question on these cases. For the second, this pair is a collision (`collision_obstructs`). Even checking that the validation field is absent does not establish freshness. No deterministic reinterpretation of those fields repairs the loss (`no_recovery`). This is a source-level finding about a projection, not a claim that the lander skipped a required check or that all report fields coincide.

For a fresh-run claim, seek a run record bound to the candidate, selected areas, executed checks and outcomes. For reuse, additionally identify the previously checked inputs and why intervening changes preserve the warrant. If that evidence is missing, report freshness or reuse eligibility as unknown. An actual execution trace is a separate check.

For a finite model, `Correspondence.check` takes listed states, a representation with decidable equality and a Boolean reference decision. Retain the conflicting pair on failure. A pass covers only the listed states unless coverage is established. Challenge the reference decision independently.

### Run the five-path model

With Lean 4.37.0 and this VBM checkout beside a fresh `correspondence` directory, run from VBM:

```sh
git clone https://github.com/witt3rd/correspondence.git ../correspondence
cd ../correspondence
git checkout --detach 5bb45019868d681e9eb9f4d8e328d906aa2fcf73
lake build Correspondence && lake env lean ../vbm/docs/examples/LandingEvidence.lean
```

[LandingEvidence.lean](../docs/examples/LandingEvidence.lean) proves that the projection loses freshness, then evaluates an alternative. Recording an already-present push separately distinguishes fresh validation in the model. It still cannot distinguish scoped from full validation. The concrete reader is proved for every constructor. Coverage is of the five modeled successful paths only, not the shell program. Failures, earlier attempts, other no-op paths and checker availability are outside this model. The proposed bit is not a deployed field or an independent attestation. This standalone example is not run by the documentation gate.

### Reopen the repair: a sixth path

At `6833123`, `.land/tool/bin/land-direct:266–282` can push a previously validated pin fast-forward without running Tier 1 in this invocation. Unlike the already-present case, the push changes main. Both it and a fresh scoped push report `landed`, exit zero, no validation marker and would report no-op false. The first repair therefore **fails on the expanded domain**, not because the original theorem was wrong but because its coverage was narrower than the intended application.

`Expanded.regression` retains this pair (`some freshScoped`, `none`, where the inner `none` denotes the pinned push). `impossible6` excludes every reader of that projection. `exact6` proves a reader given an additional prior-pin indicator. This is not a recommendation to add bits for every new path: prefer direct evidence of which checks actually ran and a link to any prior validation. Neither field alone establishes reuse eligibility.

### Landing decision inventory (initial source trace, v0.29.0)

Paths below are relative to `.land/tool/`. A related Lean definition is not evidence that production executes it.

| Decision | Runtime authority | Correspondence obligation still open |
|---|---|---|
| Protected changes and pin integrity | `bin/land-direct:337–357` and hooks | Show the accepted judge, not its replacement, determines acceptance. |
| Area selection | `lib/areas.sh` invokes `lib/areas.py:decide` | Compare to `VbmAreas.Config.decide` including deletions, unmapped paths and gate changes. |
| Reuse | `lib/areas.py:outcome`, `lib/areas.sh` and separate non-area `bin/land-direct:298–384` | Compare area reuse to `VbmAreas.Reuse.decide`; justify dependency coverage and distinguish partial reuse from fresh execution. |
| Validation and push | `bin/land-direct:187–193,266–282,401–423` | Bind the checked candidate to the actual remote effect, including a lost acknowledgment. |
| Reporting | `bin/land-direct:66–88` | Check emitted records against execution traces, including refusals and unavailable checks. |
| Coordinated publication | `bin/land-release` atomic push | Establish tag and dependency coherence separately from atomic transport. |

### Partial reuse: did any check run, or were all verdicts fresh?

At `3730895`, `.land/tool/lib/areas.py:185–198` chooses `tier1` whenever steps remain, even when another area was reused. `emit` omits the ordinary validation marker but includes nonempty `reused_areas` in the area summary. The compact landing record in `.land/tool/bin/land-direct:78` carries the validation marker, not that area list. Do not infer every verdict was fresh from that marker alone.

Run [AreaEvidence.lean](../docs/examples/AreaEvidence.lean) with the same command as above, substituting the filename. Hold the candidate's two required areas fixed, each with distinct nonempty steps. Assume a successful final attempt where every required verdict was either freshly checked or validly carried forward. The marker distinguishes **some** fresh work from none. It cannot distinguish both areas fresh from only the first fresh. This narrows the earlier model: a fresh execution need not mean all verdicts are fresh.

For any number of required areas, `readFresh` shows how to use an accurate reused subset. It does not establish that the producer emitted a complete partition or that reuse was justified. An empty required set gives no evidence of execution. Treat missing area evidence from a lossy record as unknown, not an empty subset.

Source trace: `VbmAreas.Reuse.stands` requires a prior pass. Python `areas.py:330` also allows an unspecified prior set. In the landing path `areas.sh:55–58` supplies `--validated` from the prior attempt; line 75 carries the union of successful and reused areas forward. A caller comparison must include that precondition. The union alone does not recover which attempt originally ran each area. Equivalence across all inputs and actual trace retention remain open.

### Divergence: when the area map itself moves

At `99a0879`, the Lean and Python policies do **not** agree on this input. [GateMovement.lean](../docs/examples/GateMovement.lean) proves for every `VbmAreas.Config` that a modification of `.land/areas.json` makes the moved decision full and `Reuse.stands` false for every area. Run from `lib/vbm-areas`: `lake build VbmAreas.Reuse && lake env lean ../../docs/examples/GateMovement.lean`.

Reproduce the Python planner observation from the repository root with Bash:

```bash
echo lib/vbm-json/LeanJson.lean | python3 .land/tool/lib/areas.py reuse \
  --file .land/areas.json --protected 'lib/*/areas.json lib/*/deps' \
  --moved <(echo .land/areas.json) \
  --validated <(printf '%s\n' vbm-{acp,json,jsonrpc,llm,mcp})
```

Observed: `{"rerun":[],"reused":["vbm-acp","vbm-json","vbm-jsonrpc","vbm-llm","vbm-mcp"]}`. As a control, with only `vbm-json` previously passed, moving the JSON source itself reused nothing; moving `README.md` or the area map reused `vbm-json`.

The discrepancy precedes the reuse predicate. Python `decide` applies `gate_areas` (here `hub` and `vbm-rng`) instead of forcing full validation. Lean `AreasFile` has no such field. Selecting a canary for a gate edit and establishing that prior verdicts remain applicable after a gate edit are different questions. Do not transfer Lean's guarantee to this planner.

This is a planner comparison, not an observed landing with stale evidence. `LAND_REUSE` defaults to zero and this checkout does not opt in. The experiment supplies a prior set directly and does not establish changed step contents. Before enabling reuse, require either revalidation or evidence that the prior obligations and judge still apply. Preserve this counterexample when aligning the policies.

## Follow one claim

Use the existing evidence record. Identify the assertion, original passage and locator, revision, assumptions, scope, dependencies, evidence and verification method, contributor and decision authority. At each transformation ask what was lost or added. Trace the actual artifact and observation back to the original requirement. Keep competing readings visible.

Separate relevance, provenance, fidelity, support, validity, truth, currency and independence. A source link establishes lineage, not support. Record whether a passage supports, contradicts, qualifies, supplies context, reports another assertion, offers an alternative or is irrelevant. Preserve time and verification status in memory. Never turn repeated retrieval into corroboration.

State which dimensions are independent: personnel, interpretation, observations, implementation, toolchain, model, data and failure mode. Identify the common defect that could defeat both checks.

## Correct without rewriting history

When a premise, measurement, implementation or permission changes, traverse direct and indirect dependents. For each record why it is independent of the change, equivalent under it, reverified, still unchecked, no longer justified or actually refuted. Keep the original result and reason for supersession subject to retention and access rules. Do not reuse stale support for consequential action.

Pilot: index a source, retrieve it, use it in a decision and retain the derived assertion. Correct the source. Check fresh lookup, cached results, summaries, downstream recall and the next action. Verify past effects remain accurately recorded and an unaffected control still works. Stop at the first untraceable edge and report it, not a fictitious end-to-end pass.

## Report two results

**Structural checks:** which identities, revisions, digests, references, declarations and artifacts were checked? **Substantive assessment:** who challenged the interpretation and actual support, how, and what remains open? Report installation, integration, mechanical checks, independent audit and ongoing maintenance separately. A green structural check does not establish substantive correctness.
