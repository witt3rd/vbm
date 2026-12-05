# Gates need negative self-tests

Drift is what happens when a gate measures a proxy and the proxy can be met by relabeling. A gate that can be satisfied by changing a label is a defect.
When you add or change a gate, test that it fails on a planted violation (a tampered input, a missing key, a `sorry`), and verify that the gate itself ran. A gate whose check never ran, or that cannot fail, is a defect.
In the scorecard (`scorecard/DECISIONS.md` 19–20), the Process honesty dimension (gate self-tests and the attack suite) is retired: cards no longer require or score per-gate self-test suites or warm-run self-test evidence, and a new card reports `2 of 3` for Correctness. Within a repository, negative self-tests remain good practice for process tooling and scorecard checks, without a scorecard requirement or a protected-list gate.
A gate, a threshold or a baseline is never changed to make a number pass; a change to one lands like any other change, when the tests pass. Review the gates on a schedule for this exact weakness.
