# Quantum switch proofs in Lean

[![Lean verification](https://github.com/Ustcmilkquamtum/QuantumSwitch-Lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Ustcmilkquamtum/QuantumSwitch-Lean/actions/workflows/verify.yml)
[Paper in Lean](https://ustcmilkquamtum.github.io/dilation-catalogue/lean/paper/) · [Accuracy note in Lean](https://ustcmilkquamtum.github.io/dilation-catalogue/lean/accuracy/) · [Theorem index](THEOREMS.md) · [Proof guides](Blueprint/README.md) · [Verification](VERIFICATION.md) · [Catalogue](https://ustcmilkquamtum.github.io/dilation-catalogue/)

How many calls to two unknown quantum channels are needed to simulate their quantum switch? This Lean 4 development studies two regimes. In the first, the error is fixed and the dimension grows. In the second, the error tends to zero. Access to two successive uses of a common random Stinespring dilation connects the two problems.

| Source | Results in the index | Read the statements | Read the proofs |
| --- | ---: | --- | --- |
| [Letter and Supplemental Material, arXiv v5](https://arxiv.org/abs/2611.10615v5) | 23 | [4 public statements](Specifications/Letter.lean) | [Letter](Specifications/ProvedLetter.lean) · [Paper library](Paper) |
| [Accuracy research note, Draft 2](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/) | 14 | [8 public statements](Specifications/Note.lean) | [Note](Specifications/ProvedNote.lean) · [Accuracy library](Accuracy) |

## Results

* **Exact simulation.** In dimension $d\ge 2$, no finite pair of query counts suffices. The obstruction allows the circuit to choose the next call from previous classical outcomes. The same obstruction rules out exact two-use access to a common dilation.
* **Fixed error.** For $0<\varepsilon<1/2$ fixed, the optimal switch cost and the cost for the common Haar dilation are both $\Theta(d^2)$. Measuring the control reaches error $1/2$ with one query to each channel.
* **High accuracy.** For $d\ge 2$ and $0<\varepsilon\le 1/4$, the common Haar dilation and the switch restricted to one query to the second channel cost $\Theta(d^2/\sqrt{\varepsilon})$, with absolute constants.
* **Unrestricted switch.** The note proves a fixed-order upper bound $O(d^2\varepsilon^{-1/3})$ and a lower bound $\Omega(\max\{d^{4/3}\varepsilon^{-1/3},d^2\varepsilon^{-1/4}\})$. Thus the error exponent is exactly $1/3$ for each fixed dimension. The optimal joint dependence on $d$ and $\varepsilon$ remains open.

The [model review](Blueprint/ReviewModel.md) explains named calls, references, adaptive schedules and interventions. The [theorem index](THEOREMS.md) links each source page to Lean code. The [dependency records](evidence/targets.md) list the proof declarations and axioms for each entry. [Proof differences](CORRECTIONS.md) identifies alternate calculations and additional checks.

## Build

Use [Lean 4.34.0](lean-toolchain), Python 3.10 or later, Git and a fresh checkout. Run the following from the repository root. The bootstrap script fetches the pinned dependencies and the required Mathlib cache.

```sh
python3 scripts/bootstrap.py --fetch --cache
lake --no-cache build Paper
lake --no-cache build Accuracy
lake --no-cache build Verification
```

The first two targets build the mathematical developments. The third imports both, builds the public witnesses and runs the kernel dependency audits. To reproduce the full check, including Lean4Lean and Lean Comparator on Linux, follow [VERIFICATION.md](VERIFICATION.md). The [workflow](.github/workflows/verify.yml) runs on GitHub and retains the logs for each run.

## What was checked

The [source inventory](Blueprint/sources.json) fixes 36 numbered results and one unnumbered Haar lemma. The [dependency records](evidence/targets.json) cover 91 distinct proof declarations. The paper uses 43 and the note uses 49, with one shared Haar bound.

The [verification summary](evidence/checks.json) covers 1,427 mathematical modules and 15,529 theorem declarations. The two checkers agree on 147 repeated declarations within the project and one theorem also present in the external libraries. The [named checks](evidence/audits.tsv) record the transitive axioms for 1,379 distinct theorems across 56 verification files. The [replay table](evidence/replay.tsv) reports each module separately.

Two examples illustrate the level of detail. [P.S3.4](Verification/PaperSharp.lean) tests the order of limits in the paper’s lower bound. [A.S2.1](Verification/ScorePhysical.lean) compares the theorem types of a [Gaussian proof](Blueprint/ScoreDirections.md) and a [smooth density proof](Blueprint/ScoreDensity.md). It also checks that the second derivation reaches the required estimates without appealing to the first lower bound.

The separate Comparator check covers 12 public statements in this inventory. It uses the [same pinned model](ComparatorChallenges/model.json) on both sides. The project-wide audit accepts only `propext`, `Classical.choice` and `Quot.sound`. The replay driver uses Lean4Lean as a second checker on the project’s mathematical declarations, starting from the external libraries.

The kernel checks formal propositions and their proofs. Matching those propositions to the physical model and to each manuscript requires mathematical judgment. The [scope](GAPS.md), [protocol](PLAN.md) and [dependency notes](DEPENDENCIES.md) describe the boundaries of the checks.

## Sources and credit

* Caisheng Cheng and Chenxu Li, [*Simulating the quantum switch and Stinespring dilation with quantum circuits is too inefficient to be possible*](https://arxiv.org/abs/2611.10615v5), including the Supplement. The authors worked out and verified the proofs. The acknowledgments credit Astra for suggesting the hard family.
* Caisheng Cheng, [research note of 12 December 2026](https://ustcmilkquamtum.github.io/dilation-catalogue/optimality/). Please cite this note alongside the paper when using the fixed-accuracy argument.
* [*Accuracy dependence of quantum switch simulation and Stinespring dilation*](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/), Draft 2 of 17 December 2026. Caisheng Cheng and Chenxu Li posed the problem and directed the research. AI developed the derivations and wrote the note. The authors' independent verification was in progress at publication.

AI produced the Lean formalization and the correspondence reviews in this repository. The authors' verification of the paper concerns the mathematical manuscript. No author endorsement of the Lean translation is implied.
