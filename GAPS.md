# Coverage and remaining questions

The [inventory](Blueprint/sources.json) covers the 46 numbered results in scope plus the unnumbered Haar multiplication lemma. All 47 have Lean witnesses in the [index](THEOREMS.md). The [allocation tests](Blueprint/AllocationTests.md) supply the physical estimates for A.S3.2, including adaptive schedules. The proof no longer requires a user-supplied marked-call estimate.

The [verification guide](VERIFICATION.md) distinguishes theorem checking, per-result dependency records, comparison of the sixteen public propositions, and replay of the mathematical modules. The [correspondence notes](CORRECTIONS.md) distinguish equivalent proofs from supplementary calculations. Inspect the run for the relevant commit to determine its verification status.

## What remains outside this formalization

* Translation of mathematical prose into definitions and quantifiers requires human judgment. The correspondence reports are AI-generated. The authors' review of a manuscript does not amount to an audit of this code.
* Two historical statements attributed to Bavaresco et al. and the error-correction conjecture are outside the target list. They are not assumed as new axioms.
* Draft 3 [settles the total query cost](Blueprint/ReviewOptimal.md) uniformly in dimension and error. Optimizing both channel budgets under an arbitrary allocation constraint remains a separate question.
* The paper's application arguments are described [here](Blueprint/Applications.md). The wider [catalogue of 150 applications](https://ustcmilkquamtum.github.io/dilation-catalogue/) has its own scope and is outside the theorem count.

If a source mismatch is found, preserve the original proposition, identify the exact unsupported inference and record it in [CORRECTIONS.md](CORRECTIONS.md).
