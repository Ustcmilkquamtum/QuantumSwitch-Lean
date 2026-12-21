# Formalization protocol

The project follows the [Letter and Supplement, v5](https://arxiv.org/abs/2611.10615v5)
and [the accuracy note, Draft 3](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex).
The [source inventory](Blueprint/sources.json) records an immutable target for each of the 47 statements.

## Scope

1. Model named physical queries, history-dependent instruments, the switch and the two-time dilation interface. Keep the reference system arbitrary.
2. Prove the ABA exchange with one shared draw of the dilation. Use it to connect the two tasks.
3. Prove the Letter's exact obstruction, construction, fixed-error lower bound, dimension consequences and applications. Include the supplementary lemmas.
4. Prove the note's score estimates, query restrictions, two-sided construction, lower bounds, encoded-family limitation, the two budget regimes and the pointwise separation. Check the domains and orders of all quantifiers.
5. Track where each step uses a dependency. Include a proof for each imported mathematical input outside the standard libraries.
6. Check the results against the manuscripts and replay the kernel declarations from a fresh build. Publish the source, checks and evidence together.

## Acceptance criteria

* A source match means the hypotheses, conclusions and mathematical objects were compared. Hashes alone identify text.
* A theorem check means a Lean proof of the stated claim was built and its transitive axioms were checked. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* A route check compares the main implications of the manuscript with the code. Equivalent calculations, changed proof steps, and supplementary results have separate descriptions. A theorem check alone cannot verify the prose.
* Keep the original target when a proof fails. Record the failed inference, a correction or a counterexample in [CORRECTIONS.md](CORRECTIONS.md). Record unfinished checks in [GAPS.md](GAPS.md).
* Distinguish review of the manuscripts by their authors, automated formalization, cross-review of the translations, and proof checking by software. The repository makes no inference about an author's review of the Lean files.

## Organization

`QuantumSwitch/` contains shared mathematics and physical models. `Paper/` and
`Accuracy/` contain the two developments. Mathematical lemmas shared by both
proofs can be imported in either direction as long as their dependency graph
is acyclic. The verification modules depend on the proofs. None of the
mathematics depends on those verification commands.
