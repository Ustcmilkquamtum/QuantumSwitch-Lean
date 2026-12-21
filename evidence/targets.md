# Per-result verification records

The [machine-readable records](targets.json) come from the [Lean traversal](../Verification/TargetAudit.lean). Every named declaration was checked to be a theorem in the module linked here. For each witness, the two counts give the size of its transitive project closure, including the witness. The axiom traversal continues through external imports as well. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The list of indexed dependencies includes only other named witnesses reached through types or proof terms. Two results can share an underlying lemma without either theorem calling the other. Source cross-references serve as a separate reading guide.

<a id="p-t1"></a>

## P.T1 · Exact simulation is impossible

[PDF p. 3](https://arxiv.org/pdf/2611.10615v5#page=3) · [exact.tex L4](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewExact.md)

For every d ≥ 2 and every finite pair M, N, no deterministic circuit gives the complete switch for all channels.

The qubit obstruction survives dimension reduction. Omission of either input is ruled out separately.

[Public statements](../Specifications/Letter.lean) · [Comparator configuration](../ComparatorChallenges/letter.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.exactSwitch`](../Specifications/ProvedLetter.lean#L8) | 40 | 554 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Exact.no_exact_switch`](../Paper/Exact/Binary.lean#L45) | 38 | 552 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Binary](../Verification/Binary.lean) · [Named](../Verification/Named.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Exact.dimension_transfer`](../Paper/Exact/Dimension.lean#L70), [`Paper.Exact.exact_both_queries`](../Paper/Exact/Omitted.lean#L79), [`Paper.Exact.no_one_each`](../Paper/Exact/QubitExact.lean#L43), [`Paper.Exact.no_one_use`](../Paper/Exact/QubitExact.lean#L31), [`Paper.Exact.no_one_use_unitary`](../Paper/Exact/Impossible.lean#L71), [`Paper.Exact.selected_pair_average`](../Paper/Exact/Average.lean#L75)

**Related manuscript results**  [P.S2.7](#p-s2-7)

<a id="p-c1"></a>

## P.C1 · No exact common dilation

[PDF p. 4](https://arxiv.org/pdf/2611.10615v5#page=4) · [exact.tex L17](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/Applications.md)

A circuit cannot supply a deterministic isometric dilation, even for one use. Two successive uses of a common random dilation are also impossible for every finite budget.

The public statement covers two uses of one random draw. The separate one-use theorem runs a proposed deterministic isometry routine twice with disjoint slot names. Each route would give an exact switch.

[Public statements](../Specifications/Letter.lean) · [Comparator configuration](../ComparatorChallenges/letter.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.exactDilation`](../Specifications/ProvedLetter.lean#L11) | 52 | 727 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Exact.no_single_isometry`](../Paper/Exact/SingleProvider.lean#L44) | 46 | 658 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Exact.no_exact_dilation`](../Paper/Exact/Dilation.lean#L27) | 50 | 724 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [SingleProvider](../Verification/SingleProvider.lean) · [Dilation](../Verification/Dilation.lean) · [JointReference](../Verification/JointReference.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Exact.dimension_transfer`](../Paper/Exact/Dimension.lean#L70), [`Paper.Exact.exact_both_queries`](../Paper/Exact/Omitted.lean#L79), [`Paper.Exact.no_exact_switch`](../Paper/Exact/Binary.lean#L45), [`Paper.Exact.no_one_each`](../Paper/Exact/QubitExact.lean#L43), [`Paper.Exact.no_one_use`](../Paper/Exact/QubitExact.lean#L31), [`Paper.Exact.no_one_use_unitary`](../Paper/Exact/Impossible.lean#L71), [`Paper.Exact.selected_pair_average`](../Paper/Exact/Average.lean#L75)

**Related manuscript results**  [P.T1](#p-t1) · [P.S3.1](#p-s3-1)

<a id="p-t2"></a>

## P.T2 · Optimal cost at fixed accuracy

[PDF p. 4](https://arxiv.org/pdf/2611.10615v5#page=4) · [approx.tex L11](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewPaperLower.md)

For every ε > 0 a finite construction costs O(d²/ε). For each fixed 0 < ε < 1/2 the optimum is Θ(d²).

The construction has a dimension-independent constant. Fixed-accuracy constants are chosen before the dimension. A zero-query bound covers ε ≥ 1.

[Public statements](../Specifications/Letter.lean) · [Comparator configuration](../ComparatorChallenges/letter.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.approximateSwitch`](../Specifications/ProvedLetter.lean#L14) | 388 | 4,143 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.theorem_two`](../Paper/Approximate.lean#L62) | 386 | 4,140 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Approximate](../Verification/Approximate.lean) · [Upper](../Verification/Upper.lean) · [Quadratic](../Verification/Quadratic.lean) · [PaperSharp](../Verification/PaperSharp.lean) · [Threshold](../Verification/Threshold.lean) · [InducedDiamond](../Verification/InducedDiamond.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Paper.Lower.quadratic_cost`](../Paper/Lower/Quadratic.lean#L41), [`Paper.Upper.one_query`](../Paper/Upper/Program.lean#L45), [`Paper.exponential`](../Paper/Approximate.lean#L13), [`Paper.theta`](../Paper/Approximate.lean#L39), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [P.S3.2](#p-s3-2) · [P.S3.3](#p-s3-3) · [P.S3.4](#p-s3-4) · [P.S3.10](#p-s3-10)

<a id="p-c2"></a>

## P.C2 · Optimal cost of the common Haar dilation

[PDF p. 4](https://arxiv.org/pdf/2611.10615v5#page=4) · [approx.tex L29](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/Applications.md)

At fixed 0 < ε < 1/2 any common law costs Ω(d²). For one shared Haar draw the optimal cost is Θ(d²).

The lower bound transfers through the two-time test. A joint retrieval program gives the Haar upper bound.

[Public statements](../Specifications/Letter.lean) · [Comparator configuration](../ComparatorChallenges/letter.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.approximateDilation`](../Specifications/ProvedLetter.lean#L16) | 417 | 4,560 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.common_dilation`](../Paper/CommonDilation.lean#L45) | 415 | 4,557 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Approximate](../Verification/Approximate.lean) · [Dilation](../Verification/Dilation.lean) · [JointReference](../Verification/JointReference.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Exact.costFor_zero`](../Paper/Exact/Dilation.lean#L34), [`Paper.Exact.dimension_transfer`](../Paper/Exact/Dimension.lean#L70), [`Paper.Exact.exact_both_queries`](../Paper/Exact/Omitted.lean#L79), [`Paper.Exact.no_exact_dilation`](../Paper/Exact/Dilation.lean#L27), [`Paper.Exact.no_exact_switch`](../Paper/Exact/Binary.lean#L45), [`Paper.Exact.no_one_each`](../Paper/Exact/QubitExact.lean#L43), [`Paper.Exact.no_one_use`](../Paper/Exact/QubitExact.lean#L31), [`Paper.Exact.no_one_use_unitary`](../Paper/Exact/Impossible.lean#L71), [`Paper.Exact.selected_pair_average`](../Paper/Exact/Average.lean#L75), [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [P.S4.1](#p-s4-1)

<a id="p-s2-1"></a>

## P.S2.1 · Extraction of named slots

[PDF p. 14](https://arxiv.org/pdf/2611.10615v5#page=14) · [supp.tex L297](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewExact.md)

Retain an arbitrary nonempty inventory, fill every deleted slot with identity and add fixed input and output channels.

The construction preserves arbitrary independent fillings and their complete action. Each retained name occurs once.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Circuit.extraction`](../QuantumSwitch/Circuits/Retention.lean#L92) | 2 | 55 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Binary](../Verification/Binary.lean) · [Named](../Verification/Named.lean)

<a id="p-s2-2"></a>

## P.S2.2 · Uniform mixture of retained pairs

[PDF p. 18](https://arxiv.org/pdf/2611.10615v5#page=18) · [supp.tex L449](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewExact.md)

An exact qubit circuit with positive counts gives a one-use circuit for the two diluted inputs, with weights 1/M and 1/N.

Extract each pair and mix with positive weights. The mixed coefficient identifies the complete map.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Exact.selected_pair_average`](../Paper/Exact/Average.lean#L75) | 12 | 158 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Binary](../Verification/Binary.lean)

**Related manuscript results**  [P.S2.1](#p-s2-1)

<a id="p-s2-3"></a>

## P.S2.3 · Fixed tensor decomposition

[PDF p. 20](https://arxiv.org/pdf/2611.10615v5#page=20) · [supp.tex L557](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewExact.md)

Membership in the span of the four specified matrices for every unitary pair forces a unique fixed switch coefficient and three fixed tensors.

Extend the matrix identities and recover the tensors by contractions on basis matrices. Degenerate pairs are included.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Exact.physical_vector`](../Paper/Exact/OpenTensor.lean#L140) | 6 | 174 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Binary](../Verification/Binary.lean)

<a id="p-s2-4"></a>

## P.S2.4 · One-use obstruction for diluted inputs

[PDF p. 23](https://arxiv.org/pdf/2611.10615v5#page=23) · [supp.tex L668](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewExact.md)

No one-use circuit works for any pair of positive dilution factors up to one. Agreement on all unitaries already suffices for a contradiction.

The per-branch decomposition and the two causal orders give incompatible trace constraints.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Exact.no_one_use_unitary`](../Paper/Exact/Impossible.lean#L71) | 17 | 345 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Exact.no_one_use`](../Paper/Exact/QubitExact.lean#L31) | 18 | 348 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Exact.no_one_each`](../Paper/Exact/QubitExact.lean#L43) | 20 | 361 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Binary](../Verification/Binary.lean)

**Related manuscript results**  [P.S2.3](#p-s2-3)

<a id="p-s2-5"></a>

## P.S2.5 · Dimension reduction

[PDF p. 28](https://arxiv.org/pdf/2611.10615v5#page=28) · [supp.tex L937](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewExact.md)

An exact higher-dimensional circuit yields a qubit circuit with unchanged call counts.

An isometric encoding and a trace-preserving extension transfer the entire channel, including coherences.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Exact.dimension_transfer`](../Paper/Exact/Dimension.lean#L70) | 15 | 209 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Binary](../Verification/Binary.lean)

<a id="p-s2-6"></a>

## P.S2.6 · Both inputs are necessary

[PDF p. 29](https://arxiv.org/pdf/2611.10615v5#page=29) · [supp.tex L1023](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewExact.md)

An exact simulator must query each channel at least once for d ≥ 2.

If a label is absent, indistinguishable fillings for that circuit give perfectly distinguishable ideal outputs.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Exact.exact_both_queries`](../Paper/Exact/Omitted.lean#L79) | 10 | 92 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Binary](../Verification/Binary.lean)

<a id="p-s2-7"></a>

## P.S2.7 · All finite binary inventories

[PDF p. 29](https://arxiv.org/pdf/2611.10615v5#page=29) · [supp.tex L1040](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/Exact.md)

Exact equality of complete channels fails for every finite M, N, including zero counts.

The main proof uses the physical normalized mixture. A second proof works with the unnormalized coefficient.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Exact.no_exact_switch`](../Paper/Exact/Binary.lean#L45) | 38 | 552 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Exact.no_qubit_exact`](../Paper/Exact/QubitExact.lean#L115) | 21 | 401 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Binary](../Verification/Binary.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Exact.dimension_transfer`](../Paper/Exact/Dimension.lean#L70), [`Paper.Exact.exact_both_queries`](../Paper/Exact/Omitted.lean#L79), [`Paper.Exact.no_one_each`](../Paper/Exact/QubitExact.lean#L43), [`Paper.Exact.no_one_use`](../Paper/Exact/QubitExact.lean#L31), [`Paper.Exact.no_one_use_unitary`](../Paper/Exact/Impossible.lean#L71), [`Paper.Exact.selected_pair_average`](../Paper/Exact/Average.lean#L75)

**Related manuscript results**  [P.S2.2](#p-s2-2) · [P.S2.4](#p-s2-4) · [P.S2.5](#p-s2-5) · [P.S2.6](#p-s2-6)

<a id="p-s2-8"></a>

## P.S2.8 · More than two channels

[PDF p. 29](https://arxiv.org/pdf/2611.10615v5#page=29) · [supp.tex L1056](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewExact.md)

For r ≥ 2 arbitrary channels, no fixed finite vector of query counts gives an exact complete r-switch.

Fill the other labels with identities and recover the two relevant order states. Zero entries in the inventory remain allowed.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Orders.no_exact_r`](../Paper/Exact/Many.lean#L67) | 45 | 654 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Many](../Verification/Many.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Exact.dimension_transfer`](../Paper/Exact/Dimension.lean#L70), [`Paper.Exact.exact_both_queries`](../Paper/Exact/Omitted.lean#L79), [`Paper.Exact.no_exact_switch`](../Paper/Exact/Binary.lean#L45), [`Paper.Exact.no_one_each`](../Paper/Exact/QubitExact.lean#L43), [`Paper.Exact.no_one_use`](../Paper/Exact/QubitExact.lean#L31), [`Paper.Exact.no_one_use_unitary`](../Paper/Exact/Impossible.lean#L71), [`Paper.Exact.selected_pair_average`](../Paper/Exact/Average.lean#L75)

**Related manuscript results**  [P.S2.1](#p-s2-1) · [P.S2.7](#p-s2-7)

<a id="p-s3-1"></a>

## P.S3.1 · The shared-isometry construction

[PDF p. 31](https://arxiv.org/pdf/2611.10615v5#page=31) · [s4-approximate-simulation.tex L91](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/Upper.md)

Two uses of the same isometry with accessible environments and a single intervening call to the other channel implement the switch.

A controlled permutation aligns the two copies of the environment. The factorization includes an untouched reference.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`ABA.circuit_exact_with_reference`](../QuantumSwitch/Stinespring/ABA.lean#L100) | 7 | 116 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Dilation](../Verification/Dilation.lean) · [OrdinaryABA](../Verification/OrdinaryABA.lean)

<a id="p-s3-2"></a>

## P.S3.2 · Parallel construction with explicit count

[PDF p. 32](https://arxiv.org/pdf/2611.10615v5#page=32) · [s4-approximate-simulation.tex L164](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/Upper.md)

For d = 2ⁿ and 0 < ε ≤ 1, at most 2⌈4π²d²/ε⌉ calls to A in parallel and one later call to B suffice.

The prepared program and its physical retrieval circuit have a joint error bound under every intervention.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Upper.qubits`](../Paper/Upper/Program.lean#L64) | 65 | 785 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Upper.parallel_switch`](../Paper/Upper/Program.lean#L38) | 65 | 784 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Upper.one_query`](../Paper/Upper/Program.lean#L45) | 74 | 945 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Upper](../Verification/Upper.lean)

**Related manuscript results**  [P.S3.1](#p-s3-1)

<a id="p-s3-3"></a>

## P.S3.3 · Finite simulation at every tolerance

[PDF p. 35](https://arxiv.org/pdf/2611.10615v5#page=35) · [s4-approximate-simulation.tex L453](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/Upper.md)

Every positive tolerance is achievable with a finite number of ordinary queries.

The construction applies to every finite nonempty register. In particular it includes all qubit targets.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Upper.finite_switch`](../Paper/Upper/Program.lean#L58) | 75 | 958 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Upper](../Verification/Upper.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Upper.one_query`](../Paper/Upper/Program.lean#L45)

**Related manuscript results**  [P.S3.2](#p-s3-2)

<a id="p-s3-4"></a>

## P.S3.4 · Quadratic lower bound

[PDF p. 35](https://arxiv.org/pdf/2611.10615v5#page=35) · [s4-approximate-simulation.tex L483](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewPaperLower.md)

For each 0 < ε < 1/2, all sufficiently large d obey Q ≥ c(ε)d² with c(ε) > 0.

For a hypothetical subquadratic sequence, control the two interference terms at fixed parameters and take the limits in order. The simultaneous-parameter proof is also retained.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Lower.Sharp.quadratic_cost`](../Paper/Lower/Sharp/Result.lean#L91) | 342 | 3,431 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Lower.Sharp.physical_limits`](../Paper/Lower/Sharp/Result.lean#L20) | 341 | 3,419 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Lower.Sharp.physical_interference`](../Paper/Lower/Sharp/Asymptotic.lean#L99) | 318 | 3,198 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Lower.quadratic_cost`](../Paper/Lower/Quadratic.lean#L41) | 332 | 3,376 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [PaperSharp](../Verification/PaperSharp.lean) · [Quadratic](../Verification/Quadratic.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [P.S3.5](#p-s3-5) · [P.S3.6](#p-s3-6) · [P.S3.7](#p-s3-7) · [P.S3.8](#p-s3-8) · [P.S3.9](#p-s3-9)

<a id="p-s3-5"></a>

## P.S3.5 · Expected Gram norms in both orders

[PDF p. 36](https://arxiv.org/pdf/2611.10615v5#page=36) · [s4-approximate-simulation.tex L576](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewGram.md)

Each independent Haar order has expected Gram norm excess between zero and C(r/d + 1/r).

The logarithmic moment proof recovers the single-net estimate. A separate proof uses a higher even moment. Both apply for 1 ≤ r ≤ d.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Gaussian.log_gram_bound`](../QuantumSwitch/Gaussian/LogGram.lean#L64) | 55 | 412 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Haar.gram_bound`](../QuantumSwitch/Haar/Gram.lean#L69) | 49 | 397 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [LogGram](../Verification/LogGram.lean) · [Gram](../Verification/Gram.lean) · [Polar](../Verification/Polar.lean)

<a id="p-s3-6"></a>

## P.S3.6 · Haar projection error for a replacement pattern

[PDF p. 40](https://arxiv.org/pdf/2611.10615v5#page=40) · [s4-approximate-simulation.tex L1002](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewPaperLower.md)

For both orders the root-mean-square error is bounded by C times r/d + (mA + mB)/(dr) + mA mB/(dr)².

The polynomial bound is instantiated on the actual circuit histories. The content correction keeps cross terms between shapes, with a constant independent of memory.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Lower.haar_estimate`](../Paper/Lower/HaarEstimate.lean#L62) | 129 | 1,347 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Haar.Dual.vector_residual_bound`](../QuantumSwitch/Haar/Dual/Estimate.lean#L95) | 101 | 1,069 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [HaarPatterns](../Verification/HaarPatterns.lean) · [Haar](../Verification/Haar.lean) · [ShapeProjection](../Verification/ShapeProjection.lean) · [DualHaar](../Verification/DualHaar.lean) · [DualContent](../Verification/DualContent.lean)

<a id="p-s3-7"></a>

## P.S3.7 · Bell insertion and Young sectors

[PDF p. 44](https://arxiv.org/pdf/2611.10615v5#page=44) · [s4-approximate-simulation.tex L1390](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewPaperLower.md)

The insertion Gram operator reduces the occupied Young sectors and satisfies the row and column bounds. The output sectors have the stated one-sided bound.

The calculation includes singular sectors, the empty diagram for one slot, the window norm and the unrestricted operator bound.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Lower.bell_insertion`](../Paper/Lower/Bell.lean#L52) | 34 | 441 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Lower.output_sector`](../Paper/Lower/Bell.lean#L22) | 26 | 299 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24) | 29 | 386 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Bell](../Verification/Bell.lean)

<a id="p-s3-8"></a>

## P.S3.8 · Uniform environment tails

[PDF p. 46](https://arxiv.org/pdf/2611.10615v5#page=46) · [s4-approximate-simulation.tex L1521](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewGram.md)

Outside a set of Haar probability at most Ce⁻ᶜᵈ, the two Young tails are uniformly small for all circuits. Both decay as 2⁻ᵏ above the stated threshold.

The exceptional set is fixed before the circuit. The column calculation includes the degree-d moment and the separate deterministic estimates.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Lower.Environment.uniform_tails`](../Paper/Lower/Environment/Uniform.lean#L28) | 124 | 1,129 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Lower.Environment.haar_bad_d`](../Paper/Lower/Environment/Degree.lean#L40) | 58 | 334 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Environment](../Verification/Environment.lean) · [LogColumn](../Verification/LogColumn.lean)

**Related manuscript results**  [P.S3.7](#p-s3-7)

<a id="p-s3-9"></a>

## P.S3.9 · Reverse chronological Bell tests

[PDF p. 48](https://arxiv.org/pdf/2611.10615v5#page=48) · [s4-approximate-simulation.tex L1756](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewPaperLower.md)

For disjoint lists of replaced slots, the reverse-ordered sum is at most C(|A| + |B|)/d².

The chronological argument allows arbitrary fillings of the remaining slots, with the input reference untouched.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83) | 56 | 697 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Lower.Reverse.reverse_prepared`](../Paper/Lower/Reverse/Theorem.lean#L103) | 57 | 704 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Reverse](../Verification/Reverse.lean)

**Related manuscript results**  [P.S3.7](#p-s3-7)

<a id="p-s3-10"></a>

## P.S3.10 · Dimension and qubit scaling

[PDF p. 51](https://arxiv.org/pdf/2611.10615v5#page=51) · [s4-approximate-simulation.tex L1980](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/ReviewPaperLower.md)

At fixed 0 < ε < 1/2 the optimal cost is Θ(d²), hence Θ(4ⁿ) for n qubits.

Integer ceilings and floors give finite bounds on the extended-natural minimum before passing to the powers of two.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.exponential`](../Paper/Approximate.lean#L13) | 385 | 4,125 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.theta`](../Paper/Approximate.lean#L39) | 386 | 4,134 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.qubit_theta`](../Paper/Approximate.lean#L49) | 386 | 4,135 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Approximate](../Verification/Approximate.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Paper.Lower.quadratic_cost`](../Paper/Lower/Quadratic.lean#L41), [`Paper.Upper.one_query`](../Paper/Upper/Program.lean#L45), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [P.S3.2](#p-s3-2) · [P.S3.4](#p-s3-4)

<a id="p-s4-1"></a>

## P.S4.1 · Exact and approximate two-time access

[PDF p. 51](https://arxiv.org/pdf/2611.10615v5#page=51) · [s4-applications.tex L43](https://arxiv.org/src/2611.10615v5) · [Proof guide](../Blueprint/Applications.md)

No law gives exact finite access. At fixed high accuracy every law costs Ω(d²) and the common Haar law attains Θ(d²).

The joint error is measured after averaging the two uses of one draw. The tester can process the first environment and retain arbitrary memory.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Paper.common_dilation`](../Paper/CommonDilation.lean#L45) | 415 | 4,557 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Paper.Exact.costFor_zero`](../Paper/Exact/Dilation.lean#L34) | 51 | 730 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Approximate](../Verification/Approximate.lean) · [Dilation](../Verification/Dilation.lean) · [JointReference](../Verification/JointReference.lean) · [Applications](../Verification/Applications.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Exact.dimension_transfer`](../Paper/Exact/Dimension.lean#L70), [`Paper.Exact.exact_both_queries`](../Paper/Exact/Omitted.lean#L79), [`Paper.Exact.no_exact_dilation`](../Paper/Exact/Dilation.lean#L27), [`Paper.Exact.no_exact_switch`](../Paper/Exact/Binary.lean#L45), [`Paper.Exact.no_one_each`](../Paper/Exact/QubitExact.lean#L43), [`Paper.Exact.no_one_use`](../Paper/Exact/QubitExact.lean#L31), [`Paper.Exact.no_one_use_unitary`](../Paper/Exact/Impossible.lean#L71), [`Paper.Exact.selected_pair_average`](../Paper/Exact/Average.lean#L75), [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [P.S2.7](#p-s2-7) · [P.S3.1](#p-s3-1) · [P.S3.2](#p-s3-2) · [P.S3.4](#p-s3-4)

<a id="a-s2-1"></a>

## A.S2.1 · Traceless erasure response

[PDF p. 7](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=7) · [accuracy-note.tex L358](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L358) · [Proof guide](../Blueprint/ScoreDensity.md)

Under the three score hypotheses and initial success mass at least 1/3, n ≥ c k²/√ε for small positive ε. Both constants depend only on the error coefficient.

The two proofs use the same physical tests. One uses a Gaussian Gram kernel. The other works with a smooth density on the success matrix K and proves the low-spectrum bound pointwise. Lean compares their final theorem types.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Erasure.score`](../Accuracy/Erasure/Theorem.lean#L59) | 89 | 1,064 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Score.lower`](../Accuracy/Score/Lower.lean#L83) | 68 | 807 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Score.Wirtinger.obstruction`](../Accuracy/Score/Wirtinger/Theorem.lean#L57) | 69 | 736 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Score.Wirtinger.score_parts`](../Accuracy/Score/Wirtinger/PhysicalLaw.lean#L73) | 50 | 488 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Erasure.score_by_density`](../Accuracy/Score/Polar/Physical.lean#L66) | 130 | 1,481 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Score.Polar.lower`](../Accuracy/Score/Polar/Lower.lean#L38) | 108 | 1,226 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Score.Polar.obstruction`](../Accuracy/Score/Polar/Compare.lean#L52) | 95 | 990 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Score.Polar.score_parts`](../Accuracy/Score/Polar/Theorem.lean#L28) | 52 | 479 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Score.Polar.scorelow`](../Accuracy/Score/Polar/Pointwise.lean#L127) | 68 | 674 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Score.Polar.flat_polar`](../Accuracy/Score/Polar/Haar.lean#L95) | 15 | 167 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Score.Polar.note_tail`](../Accuracy/Score/Polar/Net.lean#L84) | 18 | 122 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Erasure](../Verification/Erasure.lean) · [Score](../Verification/Score.lean) · [ScoreDirections](../Verification/ScoreDirections.lean) · [ScoreParts](../Verification/ScoreParts.lean) · [ScoreDensity](../Verification/ScoreDensity.lean) · [ScorePhysical](../Verification/ScorePhysical.lean)

<a id="a-s2-2"></a>

## A.S2.2 · One call to the other channel

[PDF p. 10](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=10) · [accuracy-note.tex L713](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L713) · [Proof guide](../Blueprint/ReviewAccuracy.md)

The one-query switch and common Haar dilation each have optimal cost Θ(d²/√ε), uniformly for d ≥ 2 and 0 < ε ≤ 1/4.

The lower bound charges only the repeated label and allows adaptive timing. The optimum counts the extra call. A direct provider proof checks the first-return argument separately.

[Public statements](../Specifications/Note.lean) · [Comparator configuration](../ComparatorChallenges/note.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.oneQuery`](../Specifications/ProvedNote.lean#L13) | 527 | 6,031 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.OneQuery.uniform`](../Accuracy/OneQuery.lean#L67) | 525 | 6,027 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.OneQuery.circuit`](../Accuracy/OneQuery.lean#L30) | 445 | 4,994 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Erasure.Direct.dilation`](../Accuracy/Erasure/Direct/Theorem.lean#L64) | 118 | 1,327 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Upper.port_bound`](../Accuracy/Upper/Ports.lean#L29) | 126 | 1,569 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [OneQuery](../Verification/OneQuery.lean) · [DirectDilation](../Verification/DirectDilation.lean) · [PortUpper](../Verification/PortUpper.lean)

**Other indexed dependencies reached in Lean**  [`Accuracy.Score.lower`](../Accuracy/Score/Lower.lean#L83), [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [A.S2.1](#a-s2-1) · [A.S5.1](#a-s5-1) · [P.S3.1](#p-s3-1) · [P.S3.4](#p-s3-4)

<a id="a-s3-1"></a>

## A.S3.1 · Two consecutive query blocks

[PDF p. 12](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=12) · [accuracy-note.tex L862](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L862) · [Proof guide](../Blueprint/ReviewAccuracy.md)

The optimal total cost is Θ(d²/√ε), whether an initial instrument selects the order or either order is prescribed.

The proof follows every classical history. A decay test handles the qubit case. A circuit for each prescribed order attains the upper bound.

[Public statements](../Specifications/Note.lean) · [Comparator configuration](../ComparatorChallenges/note.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.twoBlocks`](../Specifications/ProvedNote.lean#L15) | 492 | 5,365 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Blocks.uniform`](../Accuracy/Blocks/Theorem.lean#L49) | 492 | 5,378 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Blocks.cost_supported`](../Accuracy/Blocks/Support.lean#L50) | 16 | 122 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Blocks](../Verification/Blocks.lean) · [NullBranches](../Verification/NullBranches.lean)

**Other indexed dependencies reached in Lean**  [`Accuracy.Score.lower`](../Accuracy/Score/Lower.lean#L83), [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [A.S2.1](#a-s2-1) · [P.S3.4](#p-s3-4)

<a id="a-s3-2"></a>

## A.S3.2 · Allocation without order restrictions

[PDF p. 14](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=14) · [accuracy-note.tex L1028](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L1028) · [Proof guide](../Blueprint/ReviewAccuracy.md)

Every simulator satisfies MN√ε ≥ c d². Bounding either query count forces total cost at least of order d²/√ε.

Two calculations supply the physical moment bounds. The marked prefix tests, response estimate, Gaussian integration and exchange of labels close the product inequality.

[Public statements](../Specifications/Note.lean) · [Comparator configuration](../ComparatorChallenges/note.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.allocation`](../Specifications/ProvedNote.lean#L22) | 521 | 5,368 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Allocation.allocation`](../Accuracy/Allocation/Theorem.lean#L40) | 518 | 5,362 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Allocation.bounded`](../Accuracy/Allocation/Theorem.lean#L46) | 519 | 5,365 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Allocation](../Verification/Allocation.lean) · [AllocationTests](../Verification/AllocationTests.lean) · [Factorial](../Verification/Factorial.lean) · [HaarPhase](../Verification/HaarPhase.lean) · [HaarX](../Verification/HaarX.lean)

**Other indexed dependencies reached in Lean**  [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [P.S3.4](#p-s3-4) · [A.S5.1](#a-s5-1)

<a id="a-s4-1"></a>

## A.S4.1 · Fixed-order two-sided correction

[PDF p. 18](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=18) · [accuracy-note.tex L1265](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L1265) · [Proof guide](../Blueprint/ReviewTwoSided.md)

A fixed schedule uses at most Cd²L queries and has error at most C/L³, giving Q = O(d²/ε¹ᐟ³).

A batch of B calls precedes the A calls, followed by the remaining B calls. The same circuit handles every channel pair and reference.

[Public statements](../Specifications/Note.lean) · [Comparator configuration](../ComparatorChallenges/note.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.twoSided`](../Specifications/ProvedNote.lean#L24) | 240 | 2,955 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.TwoSided.two_sided`](../Accuracy/TwoSidedCorrection/Theorem.lean#L41) | 238 | 2,937 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.TwoSided.Q_bound`](../Accuracy/TwoSidedCorrection/Theorem.lean#L74) | 239 | 2,954 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [TwoSided](../Verification/TwoSided.lean)

**Related manuscript results**  [A.S4.2](#a-s4-2) · [A.S4.3](#a-s4-3) · [A.S4.4](#a-s4-4) · [P.S3.1](#p-s3-1)

<a id="a-s4-2"></a>

## A.S4.2 · Corrected port resource

[PDF p. 19](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=19) · [accuracy-note.tex L1353](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L1353) · [Proof guide](../Blueprint/ReviewTwoSided.md)

A normalized pair of port resources admits the required isometric readout with cubic error, moments through degree four and both commutations.

The construction supplies a Hermitian correction with norm at most four and the required sender symmetry, with O(d²L) ports.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.TwoSided.port_witness`](../Accuracy/TwoSidedCorrection/PortWitness.lean#L88) | 90 | 1,183 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [TwoSidedLemmas](../Verification/TwoSidedLemmas.lean)

<a id="a-s4-3"></a>

## A.S4.3 · Products with auxiliary contractions

[PDF p. 22](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=22) · [accuracy-note.tex L1605](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L1605) · [Proof guide](../Blueprint/ReviewTwoSided.md)

The two-insertion bound has order t². Compressed products have bound 2h for two insertions and C4ʲt³ for j ≥ 3.

The contraction chain allows the auxiliary dimension to change between factors. Sender and receiver registers are left untouched.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.TwoSided.Auxiliary.ResourceMoments.product_chain`](../Accuracy/TwoSidedCorrection/ProductChains.lean#L51) | 23 | 276 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.TwoSided.Auxiliary.ResourceMoments.two_insertions`](../Accuracy/TwoSidedCorrection/ProductChains.lean#L44) | 20 | 237 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.TwoSided.Auxiliary.ResourceMoments.compressed_two`](../Accuracy/TwoSidedCorrection/ProductBounds.lean#L59) | 11 | 62 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [TwoSidedLemmas](../Verification/TwoSidedLemmas.lean)

**Related manuscript results**  [A.S4.2](#a-s4-2)

<a id="a-s4-4"></a>

## A.S4.4 · Cubic amplitude error

[PDF p. 26](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=26) · [accuracy-note.tex L2019](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L2019) · [Proof guide](../Blueprint/ReviewTwoSided.md)

For every isometry V in the parallel channel the compressed amplitude differs from V by at most Ct³.

Compressed second-order terms cancel the normalization correction. The exponential remainder is controlled by insertion estimates on the actual input.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.TwoSided.port_amplitude`](../Accuracy/TwoSidedCorrection/PortWitness.lean#L122) | 155 | 2,036 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [TwoSidedLemmas](../Verification/TwoSidedLemmas.lean)

**Other indexed dependencies reached in Lean**  [`Accuracy.TwoSided.port_witness`](../Accuracy/TwoSidedCorrection/PortWitness.lean#L88)

**Related manuscript results**  [A.S4.2](#a-s4-2) · [A.S4.3](#a-s4-3)

<a id="a-s5-1"></a>

## A.S5.1 · Mixed qubit response

[PDF p. 28](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=28) · [accuracy-note.tex L2240](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L2240) · [Proof guide](../Blueprint/ReviewLower.md)

An absolute positive constant bounds MN(M + N)ε from below for every simulator.

The exact mixed coefficient obeys the 2MNε estimate. The full first-order vector calculation gives the 9mn bound, in both orders.

[Public statements](../Specifications/Note.lean) · [Comparator configuration](../ComparatorChallenges/note.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.mixed`](../Specifications/ProvedNote.lean#L31) | 54 | 658 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Lower.Sharp.mixed_response_lower`](../Accuracy/Lower/Sharp/Theorem.lean#L110) | 52 | 654 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Lower.mixed_response_lower`](../Accuracy/Lower/QubitBound.lean#L126) | 41 | 566 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [SharpQubit](../Verification/SharpQubit.lean) · [QubitBound](../Verification/QubitBound.lean)

**Related manuscript results**  [P.S2.6](#p-s2-6)

<a id="a-s5-2"></a>

## A.S5.2 · Output-frame lower bound

[PDF p. 30](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=30) · [accuracy-note.tex L2340](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L2340) · [Proof guide](../Blueprint/ReviewLower.md)

Every simulator needs at least c max(d², d⁴ᐟ³/ε¹ᐟ³) queries.

The output-frame test and differentiated projection give the cubic inequality. The fixed-accuracy bound and small-dimension argument complete the uniform estimate.

[Public statements](../Specifications/Note.lean) · [Comparator configuration](../ComparatorChallenges/note.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.frame`](../Specifications/ProvedNote.lean#L36) | 471 | 5,251 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Lower.Frame.frame_bound`](../Accuracy/Lower/Frame/Result.lean#L14) | 469 | 5,247 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Frame](../Verification/Frame.lean) · [FrameReduction](../Verification/FrameReduction.lean)

**Other indexed dependencies reached in Lean**  [`Accuracy.Lower.mixed_response_lower`](../Accuracy/Lower/QubitBound.lean#L126), [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [A.S5.1](#a-s5-1) · [P.S3.4](#p-s3-4) · [P.S3.7](#p-s3-7) · [A.S5.5](#a-s5-5)

<a id="a-s5-3"></a>

## A.S5.3 · Rare-activation lower bound

[PDF p. 39](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=39) · [accuracy-note.tex L3084](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L3084) · [Proof guide](../Blueprint/ReviewLower.md)

Every simulator needs at least c d²/ε¹ᐟ⁴ queries for a universal c > 0.

The proof controls the two Haar frames, rare histories, forward error and reverse-ordered contractions. The frame estimate covers the complementary regime.

[Public statements](../Specifications/Note.lean) · [Comparator configuration](../ComparatorChallenges/note.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.rare`](../Specifications/ProvedNote.lean#L38) | 574 | 6,352 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Lower.Rare.rare_bound`](../Accuracy/Lower/Rare/Result.lean#L11) | 572 | 6,349 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Rare](../Verification/Rare.lean) · [HaarPatterns](../Verification/HaarPatterns.lean)

**Other indexed dependencies reached in Lean**  [`Accuracy.Lower.mixed_response_lower`](../Accuracy/Lower/QubitBound.lean#L126), [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [A.S5.2](#a-s5-2) · [A.S5.Haar](#a-s5-haar) · [P.S3.7](#p-s3-7) · [P.S3.9](#p-s3-9) · [A.S5.5](#a-s5-5)

<a id="a-s5-haar"></a>

## A.S5.Haar · Multiplication by a conjugate entry

[PDF p. 43](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=43) · [accuracy-note.tex L3426](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L3426) · [Proof guide](../Blueprint/ReviewDual.md)

The orthogonal residual has squared norm at most the coefficient mass divided by D − k. Shape projections use the stated content denominator.

Both projections vanish off the one-box branches. The differential and tensor calculations treat the same shape projections. The vector estimate includes degree zero. The lemma is unnumbered in Draft 3.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Haar.vector_projection`](../QuantumSwitch/Haar/VectorProjection.lean#L16) | 25 | 268 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Haar.projections_content`](../QuantumSwitch/Haar/ShapeProjection.lean#L71) | 52 | 660 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Haar.projections_zero`](../QuantumSwitch/Haar/ShapeProjection.lean#L57) | 54 | 672 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Haar.Dual.vector_residual_bound`](../QuantumSwitch/Haar/Dual/Estimate.lean#L95) | 101 | 1,069 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Haar.Dual.direct_content`](../QuantumSwitch/Haar/Dual/Content.lean#L83) | 117 | 1,256 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Haar.Dual.direct_zero`](../QuantumSwitch/Haar/Dual/Content.lean#L98) | 117 | 1,259 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [ShapeProjection](../Verification/ShapeProjection.lean) · [Haar](../Verification/Haar.lean) · [DualHaar](../Verification/DualHaar.lean) · [DualContent](../Verification/DualContent.lean)

<a id="a-s5-4"></a>

## A.S5.4 · Simulation of the encoded family

[PDF p. 49](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=49) · [accuracy-note.tex L3934](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L3934) · [Proof guide](../Blueprint/ReviewLower.md)

For known activation probability p, two banks of size ⌈2⌈αk²⌉/p⌉ and two live calls give error at most Cα(p⁴ + exp(−cαk)).

The construction uses the common reset and known encoding. This upper bound is restricted to that family.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Lower.Rare.Encoded.encoded_family`](../Accuracy/Lower/Encoded/Result.lean#L23) | 121 | 1,243 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Encoded](../Verification/Encoded.lean)

<a id="a-s5-5"></a>

## A.S5.5 · Uniform lower bound for the quantum switch

[PDF p. 51](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=51) · [accuracy-note.tex L4122](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L4122) · [Proof guide](../Blueprint/ReviewOptimal.md)

A single constant a > 0 gives (M + N)³ε ≥ a d⁶ for every adaptive switch simulator, every d ≥ 2 and 0 < ε ≤ 1/4.

Pad the two-channel circuit, apply the overlapping estimates of S5.11 and S5.14, then recover the original cost M + N. The fixed-error and mixed-response bounds cover the endpoints of the reduction.

[Public statements](../Specifications/Note.lean) · [Comparator configuration](../ComparatorChallenges/note.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.uniformLower`](../Specifications/ProvedNote.lean#L45) | 1,546 | 16,070 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.uniform_lower`](../Accuracy/Optimal/Theorem.lean#L18) | 1,544 | 16,067 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.cost_lower`](../Accuracy/Optimal/Theorem.lean#L21) | 1,545 | 16,077 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.combine`](../Accuracy/Optimal/Join.lean#L76) | 6 | 90 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.of_experiments`](../Accuracy/Optimal/Consequences.lean#L18) | 377 | 3,951 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Optimal](../Verification/Optimal.lean) · [OptimalModerate](../Verification/OptimalModerate.lean) · [OptimalPrecision](../Verification/OptimalPrecision.lean) · [Specifications](../Verification/Specifications.lean)

**Other indexed dependencies reached in Lean**  [`Accuracy.Lower.Sharp.mixed_response_lower`](../Accuracy/Lower/Sharp/Theorem.lean#L110), [`Accuracy.Optimal.Moderate.Upper.Band.contradiction`](../Accuracy/Optimal/Moderate/Deep/Break.lean#L41), [`Accuracy.Optimal.Moderate.circuit_observations`](../Accuracy/Optimal/Moderate/Witness.lean#L38), [`Accuracy.Optimal.Moderate.estimate`](../Accuracy/Optimal/Moderate/Result.lean#L12), [`Accuracy.Optimal.Moments.record_estimate`](../Accuracy/Optimal/Moments/RecordEstimate.lean#L59), [`Accuracy.Optimal.Precision.directed_rows`](../Accuracy/Optimal/Precision/ActualRows.lean#L16), [`Accuracy.Optimal.Precision.estimate`](../Accuracy/Optimal/Precision/Result.lean#L8), [`Accuracy.Optimal.Precision.front_a_price`](../Accuracy/Optimal/Precision/FrontAResult.lean#L17), [`Accuracy.Optimal.Precision.head_price`](../Accuracy/Optimal/Precision/HeadResult.lean#L17), [`Accuracy.Optimal.Precision.link_rows_price`](../Accuracy/Optimal/Precision/LinkResult.lean#L17), [`Accuracy.Optimal.Precision.physical_costs`](../Accuracy/Optimal/Precision/PhysicalResult.lean#L29), [`Accuracy.Optimal.Precision.program_price`](../Accuracy/Optimal/Precision/Program/Result.lean#L69), [`Accuracy.Optimal.Precision.signed_rows`](../Accuracy/Optimal/Precision/SignedResult.lean#L15), [`Accuracy.Optimal.Precision.uniform_costs`](../Accuracy/Optimal/Precision/Uniform.lean#L31), [`Accuracy.Optimal.Shared.good_tail`](../Accuracy/Optimal/Shared/GoodTail.lean#L20), [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [A.S5.11](#a-s5-11) · [A.S5.14](#a-s5-14) · [P.S3.4](#p-s3-4) · [A.S5.1](#a-s5-1) · [A.S6.1](#a-s6-1)

<a id="a-s5-6"></a>

## A.S5.6 · Retiring directions causally

[PDF p. 53](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=53) · [accuracy-note.tex L4236](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L4236) · [Proof guide](../Blueprint/ReviewOptimal.md)

Two private instruments keep the retained list below the prescribed row cutoff after each insertion. Retiring R sites at a time costs at most q/R retirements. Released tests obey an exponential occupation bound.

The compression estimate controls the potential at a retirement. The routing law tracks the helper and test probabilities separately. The release estimate allows untouched spectators.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Optimal.Shared.Auxiliary.retirement`](../Accuracy/Optimal/Shared/Auxiliary/Retirement.lean#L68) | 95 | 1,027 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Shared.Auxiliary.Retirer.operating`](../Accuracy/Optimal/Shared/Auxiliary/Retirement.lean#L47) | 73 | 789 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Shared.Auxiliary.Retirer.probabilities`](../Accuracy/Optimal/Shared/Auxiliary/RoutingLaw.lean#L40) | 59 | 589 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [OptimalAuxiliary](../Verification/OptimalAuxiliary.lean) · [OptimalSharedInstruments](../Verification/OptimalSharedInstruments.lean) · [OptimalShared](../Verification/OptimalShared.lean)

**Related manuscript results**  [A.S5.7](#a-s5-7) · [A.S5.8](#a-s5-8) · [A.S5.10](#a-s5-10)

<a id="a-s5-7"></a>

## A.S5.7 · Collective measurement on polynomial representations

[PDF p. 54](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=54) · [accuracy-note.tex L4365](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L4365) · [Proof guide](../Blueprint/ReviewOptimal.md)

A measurement with positive matrix outcomes has the determinant-weighted Laplace transform in Eq. (185) for Hermitian H with ‖H‖ < 1. Its first moment gives the generator plus the scalar trace term, including for right translations on Haar polynomials.

Construct the measurement from complex Gaussian coordinates. Prove the transform on tensor powers and pass to direct sums, invariant summands and the Haar polynomial space.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Optimal.Shared.Auxiliary.collective`](../Accuracy/Optimal/Shared/Auxiliary/Measurement.lean#L25) | 38 | 299 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Shared.Auxiliary.layers`](../Accuracy/Optimal/Shared/Auxiliary/Measurement.lean#L35) | 42 | 335 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Shared.Auxiliary.summand`](../Accuracy/Optimal/Shared/Auxiliary/Measurement.lean#L39) | 42 | 346 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Shared.Auxiliary.haar_collective`](../Accuracy/Optimal/Shared/Auxiliary/HaarMeasurement.lean#L51) | 69 | 647 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [OptimalAuxiliary](../Verification/OptimalAuxiliary.lean) · [OptimalSharedMoments](../Verification/OptimalSharedMoments.lean)

**Related manuscript results**  [A.S5.6](#a-s5-6) · [A.S5.8](#a-s5-8) · [A.S5.12](#a-s5-12)

<a id="a-s5-8"></a>

## A.S5.8 · A common program measurement at an adaptive prefix

[PDF p. 55](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=55) · [accuracy-note.tex L4440](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L4440) · [Proof guide](../Blueprint/ReviewOptimal.md)

For the flagged Haar prefix with a fixed positive helper probability, one measurement controls both diagonal blocks for every u ≥ 1. Outside weight at most C exp(−c u R), the compression to the surviving directions has norm at most C u R.

Use the same polynomial measurement on every output label. The copy branch with fixed helper probability pays for the tilt on the frame branch. A separate theorem applies the comparison to the physical circuit.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Optimal.Program.program_bound`](../Accuracy/Optimal/Program/Result.lean#L37) | 158 | 1,534 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Program.actual_bound`](../Accuracy/Optimal/Program/Actual.lean#L23) | 237 | 2,407 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Program.simultaneous`](../Accuracy/Optimal/Program/Simultaneous.lean#L28) | 91 | 731 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Program.thresholds`](../Accuracy/Optimal/Program/Result.lean#L20) | 3 | 3 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [OptimalProgramBound](../Verification/OptimalProgramBound.lean) · [OptimalProgram](../Verification/OptimalProgram.lean) · [OptimalSharedInstruments](../Verification/OptimalSharedInstruments.lean)

**Related manuscript results**  [A.S5.6](#a-s5-6) · [A.S5.7](#a-s5-7) · [A.S5.14](#a-s5-14)

<a id="a-s5-9"></a>

## A.S5.9 · Calibration after adaptive projections

[PDF p. 56](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=56) · [accuracy-note.tex L4537](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L4537) · [Proof guide](../Blueprint/ReviewOptimal.md)

For all sufficiently large k, eight unitaries including the identity work simultaneously for all product projections with factor codimensions at most c k. The coefficients can be chosen measurably and the product-vector error is O(1/√k).

First prove uniform existence and correct a small defect. A closed constraint on the bounded coefficient set gives a Borel choice without selecting a new family of rotations for the observed projection.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Optimal.Shared.Calibration.eight_measurable`](../Accuracy/Optimal/Shared/Calibration/Selection.lean#L40) | 96 | 782 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Shared.Calibration.select_code`](../Accuracy/Optimal/Shared/Calibration/Selection.lean#L20) | 9 | 34 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [OptimalSharedCalibration](../Verification/OptimalSharedCalibration.lean) · [OptimalShared](../Verification/OptimalShared.lean)

**Related manuscript results**  [A.S5.10](#a-s5-10) · [A.S5.14](#a-s5-14)

<a id="a-s5-10"></a>

## A.S5.10 · Bell tests with an outcome-dependent direction

[PDF p. 59](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=59) · [accuracy-note.tex L4873](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L4873) · [Proof guide](../Blueprint/ReviewOptimal.md)

For either orientation, the positive test and the mean squared transfer cost at most C(1 + L/k). Summing the transfer over an orthonormal basis costs at most C(k + L).

The measurement may use all registers outside the released tests. Check the bounds at every cut, including a cut between the two calls of a padded round, and extend finite readouts to measurable instruments.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Optimal.Directional.all_cuts`](../Accuracy/Optimal/Directional/AllCuts.lean#L40) | 323 | 3,161 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Directional.complete`](../Accuracy/Optimal/Directional/Complete.lean#L85) | 322 | 3,144 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Directional.directional`](../Accuracy/Optimal/Directional/Result.lean#L54) | 243 | 2,467 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Directional.directional_finite`](../Accuracy/Optimal/Directional/Result.lean#L30) | 237 | 2,441 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Outcome.integrate_measurable`](../Accuracy/Optimal/Outcome/Kraus.lean#L54) | 5 | 13 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [OptimalDirectional](../Verification/OptimalDirectional.lean) · [OptimalMeasurement](../Verification/OptimalMeasurement.lean) · [OptimalSigned](../Verification/OptimalSigned.lean)

**Other indexed dependencies reached in Lean**  [`Accuracy.Optimal.Shared.Calibration.select_code`](../Accuracy/Optimal/Shared/Calibration/Selection.lean#L20)

**Related manuscript results**  [A.S5.6](#a-s5-6) · [A.S5.9](#a-s5-9) · [A.S5.14](#a-s5-14)

<a id="a-s5-11"></a>

## A.S5.11 · Moderate query counts

[PDF p. 60](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=60) · [accuracy-note.tex L5047](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L5047) · [Proof guide](../Blueprint/ReviewOptimal.md)

For sufficiently large k with 8k ≤ d and every q ≥ M + N, put L = q/k². In the range 1 ≤ L ≤ c₀k, every adaptive simulator satisfies L³ε ≥ c₁.

Use a rare final activation with probability 1/L. Trace the two chronological tests through the padded circuit and iterate the finite depth estimate. All thresholds are chosen before the simulator.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Optimal.Moderate.estimate`](../Accuracy/Optimal/Moderate/Result.lean#L12) | 424 | 4,686 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Moderate.circuit_observations`](../Accuracy/Optimal/Moderate/Witness.lean#L38) | 408 | 4,569 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Moderate.Upper.Band.contradiction`](../Accuracy/Optimal/Moderate/Deep/Break.lean#L41) | 21 | 106 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [OptimalModerate](../Verification/OptimalModerate.lean) · [Optimal](../Verification/Optimal.lean)

**Related manuscript results**  [A.S5.5](#a-s5-5) · [A.S5.6](#a-s5-6) · [A.S5.14](#a-s5-14)

<a id="a-s5-12"></a>

## A.S5.12 · Long moments and a measured derivative column

[PDF p. 70](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=70) · [accuracy-note.tex L6091](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L6091) · [Proof guide](../Blueprint/ReviewOptimal.md)

For sufficiently large k and z ≤ c/√(kL), the two generator powers applied to the prefix vector have norms at most Cᵐ and (CH)ᵐ for 1 ≤ m ≤ c′k. For L ≥ log²(2k), measurements independent of V_A outside the released tests give a column bound of C H² in either orientation.

Use the full prefix, including the record pattern. Lean checks ordered products, a Gaussian moment recurrence, a separate 4m-th moment of the symbol, and integrability when the chosen unit vector depends on a continuous outcome.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Optimal.Moments.long_moment`](../Accuracy/Optimal/Moments/LongMoment.lean#L20) | 335 | 3,283 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Moments.log_prefix_estimate`](../Accuracy/Optimal/Moments/PrefixEstimate.lean#L47) | 323 | 3,244 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Moments.record_estimate`](../Accuracy/Optimal/Moments/RecordEstimate.lean#L59) | 81 | 862 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Moments.Chain.DataBounds.word_symbol_moment`](../Accuracy/Optimal/Moments/Extra/Symbol.lean#L68) | 132 | 1,134 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Precision.directed_rows`](../Accuracy/Optimal/Precision/ActualRows.lean#L16) | 485 | 5,086 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [OptimalMoments](../Verification/OptimalMoments.lean) · [OptimalSymbol](../Verification/OptimalSymbol.lean) · [OptimalDirected](../Verification/OptimalDirected.lean) · [OptimalMeasurement](../Verification/OptimalMeasurement.lean) · [OptimalSharedMoments](../Verification/OptimalSharedMoments.lean)

**Other indexed dependencies reached in Lean**  [`Accuracy.Optimal.Outcome.integrate_measurable`](../Accuracy/Optimal/Outcome/Kraus.lean#L54)

**Related manuscript results**  [A.S5.7](#a-s5-7) · [A.S5.10](#a-s5-10) · [A.S5.13](#a-s5-13) · [A.S5.14](#a-s5-14)

<a id="a-s5-13"></a>

## A.S5.13 · Commuting cutoffs and sector tails

[PDF p. 71](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=71) · [accuracy-note.tex L6113](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L6113) · [Proof guide](../Blueprint/ReviewOptimal.md)

At z ≤ c/√L the six observables commute. The number, first-row and quadratic sector estimates in Eq. (253) hold for sufficiently large t, with the second frame allowed for the D terms.

Construct the first-row observable from its spectral projections. Check both frames and all prefixes, including intermediate cuts, and bound quadratic tails through powers on the polynomial space.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Optimal.Sectors.spectral_sectors`](../Accuracy/Optimal/Sectors/Result.lean#L73) | 325 | 3,564 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Sectors.sectors`](../Accuracy/Optimal/Sectors/Result.lean#L54) | 319 | 3,502 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Shared.good_tail`](../Accuracy/Optimal/Shared/GoodTail.lean#L20) | 220 | 2,203 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [OptimalSectors](../Verification/OptimalSectors.lean) · [OptimalSharedMoments](../Verification/OptimalSharedMoments.lean) · [OptimalShared](../Verification/OptimalShared.lean)

**Related manuscript results**  [A.S5.6](#a-s5-6) · [A.S5.12](#a-s5-12) · [A.S5.14](#a-s5-14)

<a id="a-s5-14"></a>

## A.S5.14 · Large query counts

[PDF p. 78](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=78) · [accuracy-note.tex L6477](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L6477) · [Proof guide](../Blueprint/ReviewOptimal.md)

There is an absolute K such that, for all sufficiently large k with 8K²k ≤ d, the following holds. For every q ≥ M + N and L = q/k² ≥ √k, every adaptive simulator satisfies (L³ + kL²)ε ≥ c.

Compare both orders in one physical experiment. Keep the projection and the two private memories explicit. The uniform cost theorem discharges the row, insertion and endpoint estimates before the final contradiction.

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Accuracy.Optimal.Precision.estimate`](../Accuracy/Optimal/Precision/Result.lean#L8) | 1,009 | 10,315 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Precision.physical_costs`](../Accuracy/Optimal/Precision/PhysicalResult.lean#L29) | 391 | 3,897 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Precision.uniform_costs`](../Accuracy/Optimal/Precision/Uniform.lean#L31) | 838 | 8,156 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Precision.program_price`](../Accuracy/Optimal/Precision/Program/Result.lean#L69) | 317 | 3,235 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Precision.signed_rows`](../Accuracy/Optimal/Precision/SignedResult.lean#L15) | 365 | 3,550 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Precision.head_price`](../Accuracy/Optimal/Precision/HeadResult.lean#L17) | 222 | 2,157 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Precision.link_rows_price`](../Accuracy/Optimal/Precision/LinkResult.lean#L17) | 254 | 2,416 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.Precision.front_a_price`](../Accuracy/Optimal/Precision/FrontAResult.lean#L17) | 259 | 2,508 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [OptimalPrecision](../Verification/OptimalPrecision.lean) · [OptimalDirected](../Verification/OptimalDirected.lean) · [OptimalEndpoints](../Verification/OptimalEndpoints.lean) · [OptimalProgram](../Verification/OptimalProgram.lean) · [OptimalSigned](../Verification/OptimalSigned.lean) · [OptimalShared](../Verification/OptimalShared.lean) · [Optimal](../Verification/Optimal.lean)

**Other indexed dependencies reached in Lean**  [`Accuracy.Optimal.Moments.record_estimate`](../Accuracy/Optimal/Moments/RecordEstimate.lean#L59), [`Accuracy.Optimal.Precision.directed_rows`](../Accuracy/Optimal/Precision/ActualRows.lean#L16), [`Accuracy.Optimal.Shared.good_tail`](../Accuracy/Optimal/Shared/GoodTail.lean#L20)

**Related manuscript results**  [A.S5.5](#a-s5-5) · [A.S5.8](#a-s5-8) · [A.S5.9](#a-s5-9) · [A.S5.10](#a-s5-10) · [A.S5.11](#a-s5-11) · [A.S5.12](#a-s5-12) · [A.S5.13](#a-s5-13)

<a id="a-s6-1"></a>

## A.S6.1 · Optimal costs and their ratio at every dimension

[PDF p. 87](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=87) · [accuracy-note.tex L7388](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/946f6d573e9d7e7892cde3c307066fe906d14ffe/docs/accuracy/draft-3/accuracy-note.tex#L7388) · [Proof guide](../Blueprint/ReviewOptimal.md)

For every d ≥ 2 and 0 < ε ≤ 1/4, the switch costs Θ(d² ε⁻¹ᐟ³). A common dilation and the one-query restriction both cost Θ(d² ε⁻¹ᐟ²). The switch-to-dilation ratio is Θ(ε¹ᐟ⁶) at every dimension.

Combine the constructive upper bound with S5.5. Prove finiteness of both costs and strict positivity of the denominator before taking the ratio. The earlier fixed-dimension and one-sided comparison statements are retained as separate checks.

[Public statements](../Specifications/Note.lean) · [Comparator configuration](../ComparatorChallenges/note.json)

| Checked witness | Modules | Declarations | Axioms |
| --- | ---: | ---: | --- |
| [`Specifications.optimalCost`](../Specifications/ProvedNote.lean#L47) | 1,732 | 18,363 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Specifications.pointwiseRatio`](../Specifications/ProvedNote.lean#L49) | 2,018 | 22,227 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Specifications.optimalSeparation`](../Specifications/ProvedNote.lean#L51) | 2,018 | 22,243 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Specifications.separation`](../Specifications/ProvedNote.lean#L40) | 888 | 10,400 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.optimal_cost`](../Accuracy/Optimal/Theorem.lean#L26) | 1,730 | 18,357 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.pointwise_ratio`](../Accuracy/Optimal/Theorem.lean#L34) | 2,016 | 22,217 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.supremum_bounds`](../Accuracy/Optimal/Theorem.lean#L40) | 2,016 | 22,222 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Optimal.supremum_ratio`](../Accuracy/Optimal/Theorem.lean#L52) | 2,016 | 22,223 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Separation.dilation_bounds`](../Accuracy/Separation/Bounds.lean#L34) | 526 | 6,036 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Separation.switch_bounds`](../Accuracy/Separation/Bounds.lean#L74) | 761 | 8,648 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Separation.fixed_dimension`](../Accuracy/Separation/Ratio.lean#L15) | 762 | 8,652 | `Classical.choice`, `Quot.sound`, `propext` |
| [`Accuracy.Separation.uniform_ratio`](../Accuracy/Separation/Ratio.lean#L72) | 886 | 10,385 | `Classical.choice`, `Quot.sound`, `propext` |

**Audit modules**  [Optimal](../Verification/Optimal.lean) · [Separation](../Verification/Separation.lean) · [Specifications](../Verification/Specifications.lean)

**Other indexed dependencies reached in Lean**  [`Accuracy.Lower.Frame.frame_bound`](../Accuracy/Lower/Frame/Result.lean#L14), [`Accuracy.Lower.Rare.rare_bound`](../Accuracy/Lower/Rare/Result.lean#L11), [`Accuracy.Lower.Sharp.mixed_response_lower`](../Accuracy/Lower/Sharp/Theorem.lean#L110), [`Accuracy.Lower.mixed_response_lower`](../Accuracy/Lower/QubitBound.lean#L126), [`Accuracy.OneQuery.circuit`](../Accuracy/OneQuery.lean#L30), [`Accuracy.OneQuery.uniform`](../Accuracy/OneQuery.lean#L67), [`Accuracy.Optimal.Moderate.Upper.Band.contradiction`](../Accuracy/Optimal/Moderate/Deep/Break.lean#L41), [`Accuracy.Optimal.Moderate.circuit_observations`](../Accuracy/Optimal/Moderate/Witness.lean#L38), [`Accuracy.Optimal.Moderate.estimate`](../Accuracy/Optimal/Moderate/Result.lean#L12), [`Accuracy.Optimal.Moments.record_estimate`](../Accuracy/Optimal/Moments/RecordEstimate.lean#L59), [`Accuracy.Optimal.Precision.directed_rows`](../Accuracy/Optimal/Precision/ActualRows.lean#L16), [`Accuracy.Optimal.Precision.estimate`](../Accuracy/Optimal/Precision/Result.lean#L8), [`Accuracy.Optimal.Precision.front_a_price`](../Accuracy/Optimal/Precision/FrontAResult.lean#L17), [`Accuracy.Optimal.Precision.head_price`](../Accuracy/Optimal/Precision/HeadResult.lean#L17), [`Accuracy.Optimal.Precision.link_rows_price`](../Accuracy/Optimal/Precision/LinkResult.lean#L17), [`Accuracy.Optimal.Precision.physical_costs`](../Accuracy/Optimal/Precision/PhysicalResult.lean#L29), [`Accuracy.Optimal.Precision.program_price`](../Accuracy/Optimal/Precision/Program/Result.lean#L69), [`Accuracy.Optimal.Precision.signed_rows`](../Accuracy/Optimal/Precision/SignedResult.lean#L15), [`Accuracy.Optimal.Precision.uniform_costs`](../Accuracy/Optimal/Precision/Uniform.lean#L31), [`Accuracy.Optimal.Shared.good_tail`](../Accuracy/Optimal/Shared/GoodTail.lean#L20), [`Accuracy.Optimal.combine`](../Accuracy/Optimal/Join.lean#L76), [`Accuracy.Optimal.of_experiments`](../Accuracy/Optimal/Consequences.lean#L18), [`Accuracy.Optimal.uniform_lower`](../Accuracy/Optimal/Theorem.lean#L18), [`Accuracy.Score.lower`](../Accuracy/Score/Lower.lean#L83), [`Accuracy.TwoSided.Q_bound`](../Accuracy/TwoSidedCorrection/Theorem.lean#L74), [`Paper.Lower.Reverse.reverse`](../Paper/Lower/Reverse/Theorem.lean#L83), [`Specifications.oneQuery`](../Specifications/ProvedNote.lean#L13), [`Young.Bell.gram_bounds`](../QuantumSwitch/Young/Bell/Domain.lean#L24)

**Related manuscript results**  [A.S2.2](#a-s2-2) · [A.S4.1](#a-s4-1) · [A.S5.5](#a-s5-5)
