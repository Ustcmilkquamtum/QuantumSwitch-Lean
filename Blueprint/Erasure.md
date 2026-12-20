# Erasure experiment in Accuracy Note Draft 2, S2.1

The physical theorem is `QuantumSwitch.Accuracy.Erasure.score` in
[Theorem.lean](../Accuracy/Erasure/Theorem.lean). The source is
`tex/lower.tex`, lines 6–84. Run `lake build Verification.Erasure` to
check the expanded three-hypothesis signature and the transitive axiom
audit in [Verification/Erasure.lean](../Verification/Erasure.lean).
[Verification/Score.lean](../Verification/Score.lean) checks the
analytical score bound used below. The [second derivation](ScoreDensity.md)
uses the note's smooth density on the physical matrix. The two physical
theorem statements are compared in [ScorePhysical](../Verification/ScorePhysical.lean).

## Registers and hypotheses

* `I` is the data register of size $k\ge 2$. The visible query output
  is `T`, with embedding `V` of the data and a basis erasure symbol
  `e` orthogonal to its image. The final output is `Y`, with its own
  data embedding `U`. None of these choices depend on $K$.
* [Channel.lean](../Accuracy/Erasure/Channel.lean) defines the actual
  rectangular matrix `W` on `I → T × (Unit ⊕ I)`. Theorems
  `W_success`, `W_erasure`, `sqrt_complete` and `W_isometry` check
  its entries and isometry equation. `W_bell` computes the output on
  half a normalized Bell pair after discarding the private register.
  The second term uses the transposed erasure effect divided by $k$.
* [Procedure.lean](../Accuracy/Erasure/Procedure.lean) models a purified
  finite circuit of $m\le n$ calls. A step is an arbitrary fixed
  isometry into the next data input and memory, followed by the
  rectangular query. A final Kraus family supplies a trace-preserving
  operation with its index retained in the purification.
  The model takes the horizon after the dummy calls prescribed in the
  lemma. Classical outcomes may be kept in the memory. The selected
  initial pure amplitudes are the fixed matrix `P x i`, where $i$
  is the Bell reference. The proof even allows an arbitrary such
  matrix of squared Frobenius mass $1/3\le w\le 1$.
* `Procedure.blocks` indexes the purified state by success/erasure
  history, with all erased letters in the rows together with $R$.
  Dephasing the history gives a direct sum, hence the sum of block
  trace norms. Each visible projection acts on the columns of the
  same amplitudes. `Procedure.Tests` asks for exactly the centered
  trace norm, the off-code mass, and the squared residual after
  projection onto the normalized line of $|\kappa\rangle$. It
  quantifies over all invertible $K$ with $0<E\le I/4$ and uses
  $L=\sqrt E$. The bound on the off-code mass is
  $\operatorname{Tr}(E)/k+c_0\varepsilon$.

## Proof connections

[Comb.lean](../Accuracy/Erasure/Comb.lean) stacks the last Kraus
operators into an isometry. `Procedure.square` embeds the input into
the data subspace of a square comb before each call. The middle
summand of the comparison index is a zero-amplitude extension block.
`extra_input` and `Procedure.history_eq` prove this equality of
amplitudes recursively, including every letter of every erasure.
No extra flag is observed. `Procedure.records_eq` transfers this
identity to the dephased blocks.

[Records.lean](../Accuracy/Erasure/Records.lean) derives homogeneity,
degree, total probability and the expected number of erasures. On the
slice $pI\le E\le 2pI$ this expectation is at most $2np\,\mathrm{mass}(P)$,
where $\mathrm{mass}(P)=w$. [Physical.lean](../Accuracy/Erasure/Physical.lean)
proves in `strict` that the slice lies in the admissible family for
$0<p\le 1/8$. It converts the two squared norms to the visible tests
using `Cut.off_trace` and `Cut.gap_trace`. The result is an instance of
`Cut.lower`, hence of `Score.lower`. The constants `Score.rate c₀`
and `Score.threshold c₀` are positive before any dimensions or
circuits are chosen. The same implication also holds without the
orthogonality promise, as `Procedure.lower` shows.

[Late.lean](../Accuracy/Erasure/Late.lean) separately checks the
delayed-reference estimates in lines 46–56. `delayed` computes the
stopped marginal for a Bell pair that was untouched at the cut,
allowing any isometric suffix on the other systems. `late` takes the
negative-outcome probability $\|F-G\|^2/4\le\varepsilon$ and that
product marginal and obtains the stated $8\sqrt\varepsilon$ bound
for normalized branches with heterogeneous private records.

## Direct first-return experiment and the dilation cost

[Direct/Theorem.lean](../Accuracy/Erasure/Direct/Theorem.lean) proves the
conclusion in `lower.tex` line 410 directly from a global simulation
guarantee. The namespace is `QuantumSwitch.Accuracy.Erasure.Direct`.
The constants are `Score.rate 8` and `Score.threshold 8`. For
$d\ge 3$ and $0<\varepsilon\le\mathrm{threshold}(8)$, the lower
bound is the ceiling of $\mathrm{rate}(8)(d-1)^2/\sqrt\varepsilon$.
`provider` bounds each simulator's own query inventory. `cost` applies
to every law on common draws, and `dilation` specializes to the
canonical Haar law. The proof has no switch reduction.

1. [Reset](../Accuracy/Erasure/Direct/Reset.lean) identifies the data
   basis with the $d-1$ nonempty labels of an option type. On the
   remaining basis vector $e$, a separate Kraus operator
   $|x_0\rangle\langle e|$ resets to a fixed code vector. The code
   Bell output is exactly `Cut.ideal`. This fixed extra Kraus operator
   contributes zero degree to a path amplitude.
2. [Stages](../Accuracy/Erasure/Direct/Stages.lean) decomposes an
   arbitrary adaptive provider at its first handoff to the tester.
   [Return](../Accuracy/Erasure/Direct/Return.lean) refines those
   histories by erasure patterns. Each block retains its own memory
   and length. The proof bounds each degree by the inventory and sums
   the probability of a marked erasure over all earlier query times.
   This supplies the two numerical hypotheses for variable lengths
   directly, so no additional padding queries are used.
3. [Timing](../Accuracy/Erasure/Direct/Timing.lean) keeps the control
   in the external reference. The user exchanges a waiting input
   with the entire first return. [Pair](../Accuracy/Erasure/Direct/Pair.lean)
   proves that the two assignments have the same amplitude after the
   data and dummy outputs are restored to the same order for each
   common isometry. [Average](../Accuracy/Erasure/Direct/Average.lean)
   evaluates fixed effects through the Borel integral and applies
   the simulation error only to the averaged ideal experiment.
4. [Purification](../Accuracy/Erasure/Direct/Purification.lean) uses
   the same Kraus family for both assignments. The two amplitudes
   have unit mass. The negative outcome has probability
   $\|F-G\|^2/4$. [Private](../Accuracy/Erasure/Direct/Private.lean)
   obtains the product marginal in the delayed assignment by tracing
   out the full suffix and applies `Erasure.late`. The result is the
   sum of the trace norms of the dephased private blocks.
5. [Public](../Accuracy/Erasure/Direct/Public.lean) and
   [Visible](../Accuracy/Erasure/Direct/Visible.lean) prove the early
   marginal identities on both sides of the simulation, including
   every off-diagonal reference entry. [Tests](../Accuracy/Erasure/Direct/Tests.lean)
   derives the two probabilities from the global guarantee, each
   with additive error $\varepsilon$, and invokes the private bound
   $8\sqrt\varepsilon$. `three_tests` combines them with mass one and
   the marked count. It is applied to the actual intervention in
   `waiting`.

[Verification.DirectDilation](../Verification/DirectDilation.lean)
checks the two conclusion signatures and the axiom dependencies of the
timing, visibility, counting and cost theorems.
