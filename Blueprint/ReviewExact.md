# Cross-check of the exact obstruction and the two-sided correction

I compared P.T1 and P.S2.1–8 with the Letter and its supplement, and
A.S4.1–4 with Draft 2. Line numbers below refer to the source versions in
[sources.json](sources.json). I found no change to the advertised
quantifiers, error metric, query counts or oracle access model. I found no
unresolved mathematical obstruction in these sections.

This is a source-level assessment of the statements and proof dependencies.
I worked on the qubit coefficient and causal arguments in P.S2, so that
part of the review is a recheck of my own work. I reviewed the separate
implementation of A.S4. The checks in
[Binary](../Verification/Binary.lean), [Many](../Verification/Many.lean),
[TwoSided](../Verification/TwoSided.lean) and
[TwoSidedLemmas](../Verification/TwoSidedLemmas.lean) test theorem types or
transitive axiom dependencies. The comparison with the manuscript and
the interpretation of a matrix as a physical operation require human
judgment.

## P.T1 and P.S2

### Which circuits are excluded

The Letter specifies the circuit model in `setup.tex`, lines 2–27, before the
statement in `exact.tex`, line 4. The detailed definition in `supp.tex`,
lines 153–220, allows classical choice of the next unused slot and
arbitrary finite quantum memory. A branch in
[Circuit](../QuantumSwitch/Circuits/Basic.lean) sums completely positive
maps. Later instruments, memory dimensions and queries can depend on its
outcome. The indices require a query to consume a fresh name and a leaf
to have exhausted the inventory. The same channel fills every name of
one label in [SwitchCircuit.output](../QuantumSwitch/QueryComplexity/Switch.lean).
The quantifiers in [no_exact_switch](../Paper/Exact/Binary.lean) exclude a
single circuit that works for all pairs. The conclusion includes both zero
counts. It concerns the full control and target map, and `Exact.reference`
extends equality to any finite reference.

The tree keeps distinct outcomes even between two retained calls. This is
how it stores the separate classical summands of P.S2.1, line 297.
[retain](../QuantumSwitch/Circuits/Retention.lean) plugs a fixed channel
tensored with the current memory identity into each removed name.
`run_retain` holds for independent linear fillings of retained slots.
`extraction` adds pre- and postprocessing, and `run_retain_reference`
preserves the reference. The tree starts with physical instruments on
their full domains. The [effective-space extension](../QuantumSwitch/Circuits/Named/Completion.lean)
and [direct-sum normalization](../QuantumSwitch/Circuits/Named/Normalize.lean)
are checked separately. [ReviewModel](ReviewModel.md) explains their
relation to the history-indexed instruments in S1.B.

### Selected pairs and normalization

P.S2.2, line 449, uses the simulation promise only on homogeneous
fillings. [select_pair](../Paper/Exact/Selection.lean) applies the
one-variable coefficient identity twice. [selected_sum](../Paper/Exact/Mixture.lean)
takes the two parameters in $[0,1]$ with inputs $(1-u)I+uA$ and
$(1-v)I+vB$. This is the convex parameterization of the positive mixtures
in the text. The intermediate independently filled slots are evaluated
by multilinearity. No correctness assumption for an individual selected
pair enters.

Writing $S$ for the full switch, the sum before division is

$$
S(A,B)+(N-1)S(A,I)+(M-1)S(I,B)+(M-1)(N-1)S(I,I).
$$

The coefficient of $S(A,I)$ thus counts the other B names. The four
coefficients sum to $MN$ and remain nonnegative for $M,N\ge1$.
[realized_pair and selected_pair_average](../Paper/Exact/Average.lean)
first relabel each retained pair to a common two-slot type.
[uniformChoice](../QuantumSwitch/Circuits/Randomize.lean) has one CP map
$X\mapsto X/(MN)$ per pair with total effect the identity. The resulting
circuit uses one A and one B and its entire channel equals the diluted
switch at $(1/M,1/N)$. The main proof `qubit_via_average` uses this
physical circuit. [no_qubit_exact](../Paper/Exact/QubitExact.lean) also
checks the obstruction directly for the sum. Only the former route
divides by the counts, after proving both positive.

### Two ordered branches

P.S2.3–4, lines 557 and 668, need fixed coefficients even at dependent
inputs. [physical_normal_form](../Paper/Exact/NormalForm.lean) assumes
support only for unitary pairs. It determines the switched coefficient
and the remaining linear and bilinear forms on *all* matrices.
[physical_vector](../Paper/Exact/OpenTensor.lean) recovers the unique
open tensor using matrix units with the input-first link convention.
The proof uses the identity, three skew-Hermitian Pauli axes, and sums
that become unitary after scaling, as verified in [Qubit](../Paper/Exact/Qubit.lean).
Bilinearity replaces the analytic continuation argument in the text.

[Target](../Paper/Exact/Target.lean) applies an annihilating linear
functional to the positive Kraus sum. A vanishing sum of squares implies
support for each summand, including when a dilution parameter equals
one. Testing the control difference gives $\sum |e|^2=W$ with
$W=\lambda_A\lambda_B$. Testing against the residual at the second axis
and at the identity plus that axis and subtracting gives
$\sum\bar e\,b(I)=0$. This finite calculation avoids a limiting argument
at a commuting pair.

[TwoSlot](../Paper/Exact/TwoSlot.lean) obtains a common family of
bilinear Kraus amplitudes for each first name from the actual circuit.
[trace_first_last](../Paper/Exact/Terminal.lean) gives the needed part of
terminal normalization. Keeping the first matrix fixed and keeping
$Y^\dagger Y$ fixed on the last slot leaves the branch trace unchanged.
In particular the last matrix unit can change its output row. This proves
the diagonal tests used in the paper without requiring the first branch
to be trace preserving or its effect to be scalar. The full off-diagonal
terminal marginal is unnecessary for these tests.

In [Causal](../Paper/Exact/Causal.lean) the tests omit the paper's
factor $1/2$. Each yields $2|e|^2+2\operatorname{Re}(\bar e\,b(I))$.
Summing over the two orders gives zero from their terminal traces and
$2W$ from the target. [no_one_use_unitary](../Paper/Exact/Impossible.lean)
requires only a unitary promise for this last contradiction. The earlier
selection step still requires the universal channel promise.

### Remaining dimensions, counts and labels

* P.S2.5, line 937, is checked by the
  [one-query wrapper](../QuantumSwitch/Circuits/Wrapper.lean),
  [encoded_switch](../QuantumSwitch/Channels/CodeSwitch.lean) and
  [dimension_transfer](../Paper/Exact/Dimension.lean). A query outside
  the code is stored and returned, while a real dummy call is made and
  its output discarded. The extended identity pinches the two sectors.
  Both control indices survive restriction to the code.
* P.S2.6–7, lines 1023 and 1040, use the independent
  [omission test](../Paper/Exact/Omitted.lean). The two orthogonal
  outputs exclude even error strictly below $1/2$ if either input is
  absent. This covers $M=N=0$ before division in the binary argument.
* P.S2.8, line 1056, uses the full permutation control on $r$ labels.
  [recover_pair](../Paper/Exact/PairChannel.lean) keeps the same Kraus
  pair in the two selected orders, preserving interference.
  [no_exact_r](../Paper/Exact/Many.lean) retains all occurrences of both
  selected labels, including the case of an empty retained set.

## A.S4

### Uniform statement and port resource

A.S4.1 in `accuracy-note.tex`, lines 1252–1262, chooses the constant and
threshold before $d,L$ and the circuit before $A,B$.
[fixed_length and two_sided](../Accuracy/TwoSidedCorrection/Theorem.lean)
preserve this order, with $n=d^2 L$, $m\le(2d^2-d)L$ and a final cost
$m+2n+1\le(4d^2-d)L+1$. [Parameters](../Accuracy/TwoSidedCorrection/Parameters.lean)
sets a dimension-independent threshold and checks rounding up the cube
root for $0<\varepsilon\le1/4$. `Q_bound` uses an attained minimum.

A.S4.2, lines 1322–1580, is exposed by
[Readout.Full](../Accuracy/TwoSidedCorrection/PortWitness.lean).
I checked the following points in the construction.

* [encoding](../Accuracy/TwoSidedCorrection/Encoding.lean) uses a uniform
  amplitude and ordered deletion of the selected port.
  [sender_identity](../Accuracy/TwoSidedCorrection/SenderIdentity.lean)
  keeps the receiver transpose. The sector decomposition
  [Full.resolution](../Accuracy/TwoSidedCorrection/PortDimension.lean)
  and [singular_formula](../Accuracy/TwoSidedCorrection/PortCoefficients.lean)
  give $s_{\lambda i}=r_{\lambda i}z_\mu/w_\lambda$ with input mass
  $w_\lambda^2/(d r_{\lambda i})$. Multiplying by $s_{\lambda i}^2$
  gives $z_\mu^2 r_{\lambda i}/d$.
* [WeylRatio](../Accuracy/TwoSidedCorrection/WeylRatio.lean) retains
  cancellation between both sides of a row. [ProfileCost](../Accuracy/TwoSidedCorrection/ProfileCost.lean)
  bounds the averaged sixth moment by $O(L^{-6})$ and the omitted mass by
  $O(L^{-13})$, including the factor $1/d$ for the receiving row.
  [condition](../Accuracy/TwoSidedCorrection/ProfileCondition.lean)
  uses the same denominator on the two sizes. The
  [chosen size](../Accuracy/TwoSidedCorrection/ProfileSizes.lean)
  satisfies $m\ge d^2$, enough room for the
  [polar extension](../Accuracy/TwoSidedCorrection/PortPolar.lean).
* [PortAmplitude](../Accuracy/TwoSidedCorrection/PortAmplitude.lean)
  uses the cap two on the support and one on its complement.
  [PortNormalization](../Accuracy/TwoSidedCorrection/PortNormalization.lean)
  controls the scale before division. The witness includes the
  normalized resources, isometry, full-space norm bound, scalar moments,
  both commutations and $O(t^3)$ encoding error for $t=L^{-1}$.

### Products and the exponential remainder

For A.S4.3, lines 1581–1709, the key estimate is
[$\|H U H\iota_\chi\|^2\le180\mu_4$](../Accuracy/TwoSidedCorrection/Covariance.lean).
The auxiliary dimensions may change. The small dimension argument
in [TensorBound](../Accuracy/TwoSidedCorrection/TensorBound.lean)
covers $d=2$ before inversion of the six-permutation Gram matrix.
For $d\ge3$ the proof derives the expansion from
[cube symmetry](../Accuracy/TwoSidedCorrection/CubeExpansion.lean).
The reverse-cycle estimate
[qEac_bound](../Accuracy/TwoSidedCorrection/Contractions.lean) uses a
[weighted trace inequality](../Accuracy/TwoSidedCorrection/Tracial.lean)
and sums of fourth moments to give $d^2\mu_4$. This replaces the
partial-transpose interpolation argument. The
[Gram inverse](../Accuracy/TwoSidedCorrection/PermutationGram.lean)
gives the additional $d^{-2}$ suppression for the *other* cycle, as
required by its two block traces. The resulting
[compressed pair](../Accuracy/TwoSidedCorrection/ProductBounds.lean)
costs at most $2h$ and the
[longer products](../Accuracy/TwoSidedCorrection/ProductChains.lean)
cost at most $C4^j t^3$.

For the cancellation in lines 1710–1823, set $P=VV^\dagger$ with the
sender factors implicit. The signs of the two commutators in
[Generators](../Accuracy/TwoSidedCorrection/Generators.lean) are
$G=HP-PH$ and $G_2=PHPH-HPHP$. On the range of $P$,

$$
(HPH+HGP)P=H^2P,\qquad (GPH+G_2P)P=0,\qquad
G^2P=-PH(I-P)HP.
$$

The linear term compresses to $-2hV$, canceled by $2hV$ from $H^2$.
`compressed_second_order` computes twice the remaining change as
$V(R-I)$. [normalizer_remainder](../Accuracy/TwoSidedCorrection/Normalization.lean)
bounds the error in replacing $R^{-1/2}$ by $I+(I-R)/2$ by
$3\|I-R\|^2$. These signs and factors of two cancel exactly.

Smallness of $\|H\|$ would be unjustified. [Taylor](../Accuracy/TwoSidedCorrection/Taylor.lean)
instead bounds the remainder of the full exponential between two
end factors. The one- and two-insertion bounds $u=O(t)$ and $w=O(t^2)$
give, for $B\ge\|G+G_2\|$,

$$
(5u+2w)w+(u+2w)e^B(1+2B)w.
$$

This includes terms containing $G_2$ and the mixed terms from both
external factors. [EstimatedEdges](../Accuracy/TwoSidedCorrection/EstimatedEdges.lean)
supplies the bounds with the actual cutoff and clipped operators.

### Estimated preparation and rotation

The early estimator in lines 1824–1945 needs a bound on the full
program space and more accurate moments at the sampled input.
[EarlyProgram](../Accuracy/TwoSidedCorrection/EarlyProgram.lean)
takes the row limit $32dL$, proves $\|C\Pi\|^2\le33$ and bounds
$d^4\|(I-\Pi)\iota_b\|$ by $t^4$.
[middle_cutoff](../Accuracy/TwoSidedCorrection/Cutoff.lean)
controls the middle projection between two insertions by a leakage
term and a variance term. [early_program](../Accuracy/TwoSidedCorrection/EarlyResource.lean)
gives bias at most $8t^4$ and Gram error at most $80t^4+6ht$.
The latter is cubic. [prepared_isometry](../Accuracy/TwoSidedCorrection/PreparedNumerator.lean)
uses $\|C\Pi\|\le6$ and the size threshold on the whole program space.

For the last batch in lines 1946–2005,
[late_estimator](../Accuracy/TwoSidedCorrection/LateDilation.lean)
recovers $P$ before clipping, with variance $(d^2I-P)/n$.
[ClippingCompression](../Accuracy/TwoSidedCorrection/ClippingCompression.lean)
uses the reflection about the range of $P$. The compressed bias and
the squared error on the program are each at most $d^2/n=t$.

In A.S4.4, lines 2006–2097, [numerator_size](../Accuracy/TwoSidedCorrection/EstimatedNumerator.lean)
gives an $O(t^2)$ change *before* averaging the programs.
`normalized_numerator` then bounds the product error by $O(t^4)$.
[ProgramComparison.mul](../Accuracy/TwoSidedCorrection/ProgramComparison.lean)
tracks both left and right errors of order $\sqrt t$ and their
compression of order $t$. Their product contributes order $t$ with
the matrices still in their original order.
[late_error](../Accuracy/TwoSidedCorrection/LateError.lean) gives a cubic
remainder plus $162ht$. [fixedAmplitude_bound](../Accuracy/TwoSidedCorrection/FixedAmplitude.lean)
instantiates [amplitude_bound](../Accuracy/TwoSidedCorrection/Amplitude.lean)
for arbitrary isometric $V$. Thus the estimates needed by the
abstract expansion are discharged in the physical application.

### From the amplitude to the implemented channel

The final argument in lines 2100–2222 has three distinct obligations.

1. **Access to wires.** [early_factor](../Accuracy/TwoSidedCorrection/EarlyFactor.lean)
   separates private records from the early preparation.
   [aligned_kraus](../Accuracy/TwoSidedCorrection/PhysicalArm.lean)
   and [process_product](../Accuracy/TwoSidedCorrection/PhysicalChannel.lean)
   implement the common permutation of discarded records as a
   reindexing of Kraus operators. The physical arm uses accessible
   systems only. The analysis can choose purifications of the early
   channels consistent with the fixed late isometry.
2. **Reference and interference.** [common_bound](../Accuracy/TwoSidedCorrection/CommonState.lean)
   uses one normalized residual state across both controls. The
   control-zero projection is exact. The control-one error is bounded
   in operator norm. [noise_complete](../Accuracy/TwoSidedCorrection/OrthogonalNoise.lean)
   gives residual effect $I-K_0^\dagger K_0$. Its norm is at most
   $2a$ for $a=\|K_0-S_V\|$. [joint_error_withRef](../Accuracy/TwoSidedCorrection/JointError.lean)
   bounds the trace norm by $4a$ for arbitrary reference states,
   giving [complete error](../Accuracy/TwoSidedCorrection/ProjectedBound.lean)
   at most $2a$. There is no square-root loss.
   [exact_switch](../Accuracy/TwoSidedCorrection/IdealSwitch.lean)
   identifies the same ideal channel after discarding the logical
   records. [CompleteBound.iff_diamond](../QuantumSwitch/Channels/Diamond.lean)
   connects the reference test to QIT's diamond trace distance.
3. **Actual queries.** [batch_bound](../Accuracy/TwoSidedCorrection/BatchBound.lean)
   applies the pointwise result to the average with one common late
   dilation. [Yoshida.physical](../QuantumSwitch/Stinespring/Yoshida/Physical.lean)
   realizes that batch by fixed operations surrounding ordinary B
   calls with a private spectator. [query_order](../Accuracy/TwoSidedCorrection/QueryOrder.lean)
   builds a single circuit before the channel pair is chosen.
   [Follows](../Accuracy/TwoSidedCorrection/FixedOrder.lean) requires
   singleton instruments, and [Follows.inventory](../Accuracy/TwoSidedCorrection/FixedBatch.lean)
   proves that the list exhausts its inventory without repetition.
   The physical order is $B^n,A^m,B^{n+1}$, including the live call.

The proof choices above verify the claimed bounds. They do not certify
every intermediate derivation in the manuscript as a separate theorem.
