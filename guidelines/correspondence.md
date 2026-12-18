# Preserve meaning across boundaries

For a substantial investigation, specify objective, scope and exclusions, baseline, acceptance, rejection, inconclusive outcomes, justified resources, stopping condition, who can change the mission and where the result goes. Stop rather than silently expanding scope. This is not paperwork for routine edits.

## Can the representation answer the question?

Source: *Correspondence*, unpublished revision `bf2149ef72464990def1b7c0c7a18ce3c6b2949a`, `DISCIPLINE.md` (claim, warrant, boundary), `Correspondence/Foundations.lean` (C1–C4) and `Correspondence/Finite.lean` (C7). This is a source attribution, not a build dependency. The general discipline asks whether the reason for relying on a claim survives a transformation. Its mathematical core addresses a narrower question.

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

## Follow one claim

Use the existing evidence record. Identify the assertion, original passage and locator, revision, assumptions, scope, dependencies, evidence and verification method, contributor and decision authority. At each transformation ask what was lost or added. Trace the actual artifact and observation back to the original requirement. Keep competing readings visible.

Separate relevance, provenance, fidelity, support, validity, truth, currency and independence. A source link establishes lineage, not support. Record whether a passage supports, contradicts, qualifies, supplies context, reports another assertion, offers an alternative or is irrelevant. Preserve time and verification status in memory. Never turn repeated retrieval into corroboration.

State which dimensions are independent: personnel, interpretation, observations, implementation, toolchain, model, data and failure mode. Identify the common defect that could defeat both checks.

## Correct without rewriting history

When a premise, measurement, implementation or permission changes, traverse direct and indirect dependents. For each record why it is independent of the change, equivalent under it, reverified, still unchecked, no longer justified or actually refuted. Keep the original result and reason for supersession subject to retention and access rules. Do not reuse stale support for consequential action.

Pilot: index a source, retrieve it, use it in a decision and retain the derived assertion. Correct the source. Check fresh lookup, cached results, summaries, downstream recall and the next action. Verify past effects remain accurately recorded and an unaffected control still works. Stop at the first untraceable edge and report it, not a fictitious end-to-end pass.

## Report two results

**Structural checks:** which identities, revisions, digests, references, declarations and artifacts were checked? **Substantive assessment:** who challenged the interpretation and actual support, how, and what remains open? Report installation, integration, mechanical checks, independent audit and ongoing maintenance separately. A green structural check does not establish substantive correctness.
