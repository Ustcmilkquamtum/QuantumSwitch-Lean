# Reading the proof map

P identifies [arXiv:2611.10615v5](https://arxiv.org/abs/2611.10615v5), including its Supplement. A identifies [Accuracy dependence of quantum switch simulation and Stinespring dilation, Draft 3](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex). They have separate numbering. The identifiers T and C refer to a Letter theorem and corollary respectively.

[sources.json](sources.json) records the hashes of 19 TeX files and the single-file note, together with 46 numbered statements and the unnumbered Haar lemma. For example, the following command recovers the *original* statement of A.S4.1 after checking every hash. It uses Python 3.10 or newer.

```sh
python scripts/sources.py /path/to/flat-v5 /path/to/accuracy-note.tex --show A.S4.1
```

The fingerprints treat LF and CRLF alike. They cover even unnumbered derivations in the files. The inventory omits the two historical statements attributed to Bavaresco et al. and the conjecture on optimal error correction from the verification targets. It does not treat them as hypotheses.

## How to read a review

These guides and the first-person reviews were written by AI agents working on the Lean development. Some agents also contributed to the arguments they reviewed. The reviews explain the translation choices and their limitations. They do not record personal approval from either author. The earlier reviews identify Draft 2 where they refer to source lines in that version. All statements through A.S5.4 are unchanged. The [current proof guide](ReviewOptimal.md) covers A.S5.5–14 and the stronger A.S6.1. The [indexed pages and lines](../THEOREMS.md) refer to Draft 3.

| Question | Guides |
| --- | --- |
| Which circuits, slots, laws and reference systems are allowed? | [Model correspondence](ReviewModel.md), [exact framework](Exact.md) |
| How does the exact obstruction work? | [Binary and multiple switches](ReviewExact.md), [single-use dilation](Applications.md) |
| How is the approximation built? | [ABA and the port construction](Upper.md), [applications](Applications.md) |
| Why must the cost be quadratic? | [Lower bound](ReviewPaperLower.md), [Wishart and Gram estimates](ReviewGram.md), [Haar contractions](ReviewDual.md) |
| How does the accuracy proof connect to a physical circuit? | [Overview](Accuracy.md), [erasure tests](Erasure.md), [Wirtinger score](ScoreDirections.md), [smooth density](ScoreDensity.md), [allocation](AllocationTests.md) |
| What gives the accuracy exponents? | [One query and unrestricted allocation](ReviewAccuracy.md), [three-block construction](ReviewTwoSided.md), [lower bounds](Lower.md), [frame, activation and encoded family](ReviewLower.md) |
| Why does the lower bound now match in both parameters? | [The uniform lower bound, both query ranges and the ratio](ReviewOptimal.md) · [Lean entry points](../Accuracy/Optimal/README.md) |

The [per-result records](../evidence/targets.md) distinguish related manuscript entries from dependencies the kernel actually reaches. Some routes are additional proofs of an estimate and are checked separately.

## Cross-references to preserve

* A (4) and (5) use the exchange in P.S3.1 and the intervention in P.S4.1. A (6) uses P.S3.4 at fixed error 1/4, monotonicity, and a separate argument covering finitely many small dimensions. The current note cites v5.
* P.S3.2 is stated on qubits. P.S3.10 extends the construction to all finite dimensions. P.S4.1 uses arbitrary laws on common dilations for the lower bound and the specific Haar law for the matching upper bound.
* A.S5.1 is also needed at small dimensions by A.S2.2 and A.S5.2. A.S5.3 uses A.S5.2 for a large-budget case. Their two lower bounds have different crossover behaviour. A.S5.5 improves the joint dependence.
* A.S4.1 requires an actual fixed-order construction and an absolute bound in both parameters. An estimate valid at each fixed dimension is insufficient. A.S5.5 supplies the converse and A.S6.1 states the matching joint costs.
* The port construction and parts of the lower bounds refer to Caisheng Cheng's [12 December research note](https://ustcmilkquamtum.github.io/dilation-catalogue/optimality/) and [the paper](https://arxiv.org/abs/2611.10615v5). They are tracked as mathematical dependencies. A bibliographic reference alone cannot discharge a Lean goal.
