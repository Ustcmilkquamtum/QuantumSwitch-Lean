# Accuracy Note Draft 2, Sections 2–4

The reference is the [fixed version of the note](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/680d2b8a954161b2c81d67cceb33be5911af31be/docs/accuracy/accuracy-note.tex).
The equation labels below are the TeX labels in that version.
Each theorem is in `QuantumSwitch.Accuracy` with the indicated namespace.

For a target register `T`, write $d$ for its cardinality.
[SwitchCircuit](../QuantumSwitch/QueryComplexity/Switch.lean) has two
budgets $M,N$. Every root-to-leaf classical history uses the same
inventory of named slots. A measurement can select the next slot.
The [complete error bound](../QuantumSwitch/Channels/CompleteBound.lean)
uses normalized trace distance on joint inputs with an arbitrary finite
reference. The same circuit must satisfy this bound for **every** pair
of channels. Throughout the complexity statements, $d\ge 2$ and
$0<\varepsilon\le 1/4$.

| Note | Lean conclusion | Statement and axiom check |
| --- | --- | --- |
| A.S2.1, `lem:score` | [Erasure.score](../Accuracy/Erasure/Theorem.lean), [Score.lower](../Accuracy/Score/Lower.lean) and [Direct.dilation](../Accuracy/Erasure/Direct/Theorem.lean) | [Erasure](../Verification/Erasure.lean), [Score](../Verification/Score.lean), [ScoreDirections](../Verification/ScoreDirections.lean), [ScoreParts](../Verification/ScoreParts.lean), [DirectDilation](../Verification/DirectDilation.lean) |
| A.S2.2, `thm:one` | [OneQuery.circuit and OneQuery.uniform](../Accuracy/OneQuery.lean) | [OneQuery](../Verification/OneQuery.lean) |
| A.S3.1, `thm:blocks` | [Blocks.circuit](../Accuracy/Blocks/Lower.lean) and [Blocks.uniform](../Accuracy/Blocks/Theorem.lean) | [Blocks](../Verification/Blocks.lean) |
| A.S3.2, `thm:allocation` | [Allocation.allocation and consequences](../Accuracy/Allocation/Theorem.lean) | [Allocation](../Verification/Allocation.lean), [Factorial](../Verification/Factorial.lean), [AllocationTests](../Verification/AllocationTests.lean) |
| A.S4.1, `thm:two` | [TwoSided.two_sided and TwoSided.Q_bound](../Accuracy/TwoSidedCorrection/Theorem.lean) | [TwoSided](../Verification/TwoSided.lean), [TwoSidedLemmas](../Verification/TwoSidedLemmas.lean) |

The verification files include signatures exposing the assumptions of
the main statements. For example, `lake build Verification.Allocation`
checks the unrestricted product bound and the dependencies of both
constructions of the moment estimates.

## A.S2.1. The private erasure records

[Erasure.md](Erasure.md) describes the physical channel and circuit,
including the three tests in `eq:scorehyp`. The analytical result also
applies to a finite family of histories of different lengths. It uses
a query bound $n$, an initial selected mass $1/3\le w\le 1$, and a
fixed test constant $c_0$. No division by the probability of a
particular history is required.

1. [Hypotheses](../Accuracy/Score/Hypotheses.lean) and
   [Approximation](../Accuracy/Score/Approximation.lean) separate each
   failure amplitude from the projected success amplitude. The
   reference remains a matrix index. There is a separate private
   tensor factor for every erasure, including its coherences.
   The success and erasure alternatives are dephased at each call.
   The family of raw coefficients is fixed before the channel is
   chosen.
2. For the integration step, take a standard complex Gaussian matrix
   $X$, put $Z=X/(32\sqrt{k})$, and use
   $E=3pI/2+p(Z+Z^\dagger)/2$ and $C=I-E$.
   On $\lVert Z\rVert\le 1/2$ this gives $pI\le E\le 2pI$.
   [Cutoff](../Accuracy/Score/Cutoff.lean),
   [CutoffMass](../Accuracy/Score/CutoffMass.lean),
   [Integration](../Accuracy/Score/Integration.lean) and
   [Center](../Accuracy/Score/Center.lean) implement the
   compactly supported score test. The Gaussian tail and the
   [Wirtinger integration by parts](../QuantumSwitch/Gaussian/Wirtinger.lean)
   control the extra cutoff derivative. The comparison loss for an
   error of trace norm $\delta$ is at most $1024\delta$.
   [Targets](../Accuracy/Score/Targets.lean) computes the centered
   score $wp(1-1/k^2)/2$. [ScoreDirections](ScoreDirections.md)
   identifies it with $-p/2$ times the real part of the original
   functional, proves the exact value in `eq:scoreidealJ` and
   derives the same obstruction directly from the physical integrand.
   [PhysicalLaw](../Accuracy/Score/Wirtinger/PhysicalLaw.lean) gives
   a single probability measure and traceless operator field for all
   continuously differentiable responses, as required by `eq:scoreparts`.
3. For `eq:scoreproduct`–`eq:scorecoeff` the proof first takes the
   Haar average of the Gram matrix of the successful monomials.
   [HaarGram](../Accuracy/Score/HaarGram.lean),
   [HaarMean](../Accuracy/Score/HaarMean.lean) and
   [Physical](../Accuracy/Score/Physical.lean) identify the result
   with a polynomial in $C,E$. The commutation with tensor powers
   uses the shared unitary-invariance theorem. This order of
   calculation differentiates the averaged polynomial directly.
   No differentiability of the matrix square root at a singular
   matrix is needed.
4. [Jet](../Accuracy/Score/Jet.lean) differentiates the tensor
   products. [Kernel](../Accuracy/Score/Kernel.lean) and
   [Signs](../Accuracy/Score/Signs.lean) give the low-spectrum
   comparison, with the opposite signs of the $C$ and $E$ terms.
   The [Bell metric](../Accuracy/Score/BellMetric.lean) and
   [overlap calculation](../Accuracy/Score/Overlap.lean) give the
   mixed-reference contribution $m/k^2$ for $m$ erasures.
   [Transport](../Accuracy/Score/Transport.lean) and
   [Loss](../Accuracy/Score/Loss.lean) control the remaining
   component by the centered private marginal and the erasure
   moment bound.
5. [Budget](../Accuracy/Score/Budget.lean),
   [Parameters](../Accuracy/Score/Parameters.lean) and
   [Lower](../Accuracy/Score/Lower.lean) close `eq:scoreclose`.
   The scale uses $\ell=\max(n,k^2)$ and $p=\gamma k^2/\ell$.
   Only the upper bound on the degree and expected erasure count
   is enlarged to $\ell$. This keeps the actual records unchanged.
   The explicit positive constants are
   $b=\eta\gamma/(5\max(c_0,1))$ and
   $\varepsilon_0=(b/2)^2$. The conclusion is
   $b k^2/\sqrt\varepsilon\le n$.

## A.S2.2. The input to the single query

[Existence](../Accuracy/Cut/Existence.lean),
[Prefix](../Accuracy/Cut/Prefix.lean) and
[Routes](../Accuracy/Cut/Routes.lean) cut each history just before
its first query to the other channel. Its position can depend on
everything observed up to then. The suffix is arbitrary.
[Polynomial](../Accuracy/Cut/Polynomial.lean) and
[Cost](../Accuracy/Cut/Cost.lean) prove the required polynomial
dependence and the expected erasure count for this physical prefix.

For $d\ge 5$, the construction reserves a $k=d-3$ dimensional code,
an erasure flag and two other flags.
[OneEffect](../Accuracy/Cut/OneEffect.lean) supplies the effect
comparison on control zero. [OneBell](../Accuracy/Cut/OneBell.lean)
and [OneControl](../Accuracy/Cut/OneControl.lean) check the
Bell-input comparisons on control one. The proof of
[OneCut](../Accuracy/Cut/OneCut.lean) uses the corrected-unitary
test shared with A.S3.1 to bound the private marginal. The same
three score tests follow with $w=1$ and $c_0=28$.

For the remaining dimensions, [Costs](../Accuracy/Cut/Costs.lean)
uses the qubit response bound from A.S5.1. Above the small-error
threshold, it invokes the paper's [fixed-error lower bound](../Paper/Lower/Quadratic.lean)
at error $1/4$. This avoids any loss of uniformity as the dimension
or accuracy changes. [OneQuery.uniform](../Accuracy/OneQuery.lean)
writes the attained minima as $Q_d^{(1)}=m+1$ and $D_d=n$.
Its lower estimate charges only the $m$ repeated queries in the
switch. Routing a common dilation simulator through the switch
therefore gives the lower estimate for $n$ with the same constant.
The [port upper construction](../Accuracy/Upper/Ports.lean) charges
both channel types in $Q_d^{(1)}$.

## A.S3.1. Two consecutive runs

[Order](../Accuracy/Cut/Order.lean) defines the initial choice and the
two prescribed orders. The choice may come from an input-dependent
instrument. In [Choice](../Accuracy/Blocks/Choice.lean), control
comparison on the same Bell input shows that one order has mass at
least $1/3$ on its corresponding control. The proof retains this
subnormalized outcome.

* The unitary corrections in `eq:blockcorrect` work on both orders.
  [Transfer](../Accuracy/Cut/Transfer.lean) and
  [Twirl](../Accuracy/Cut/Twirl.lean) transfer the input rotation to
  the reference and average there. The stopped marginal is independent
  of the later unitary. This argument also works when the circuit can
  return to its initial label, as required by A.S2.2.
* For $d\ge 3$, [History](../Accuracy/Blocks/History.lean) and
  [Emission](../Accuracy/Blocks/Emission.lean) give a homogeneous
  expansion of the selected history. [Tests](../Accuracy/Blocks/Tests.lean)
  verifies the score hypotheses with $k=d-1$ and $c_0=20$. The
  extension on the orthogonal subspace leaves that subspace unchanged.
  Its contribution is included in the history expansion.
* For $d=2$, [Decay](../Accuracy/Blocks/Decay.lean) implements
  `eq:blockqubit`. [Quiet](../Accuracy/Blocks/Quiet.lean) and
  [Population](../Accuracy/Blocks/Population.lean) keep the
  no-emission trajectories and the two visible populations separate.
  [Observed](../Accuracy/Blocks/Observed.lean) bounds the radial
  error and the polynomial degree. [Circle](../Accuracy/Blocks/Circle.lean)
  and [Moment](../Accuracy/Blocks/Moment.lean) compute the mean square
  on circles using normalized Haar measure. The comparison in
  [Compare](../Accuracy/Blocks/Compare.lean) yields
  $(M+N)\sqrt{\varepsilon}\ge 1/3600$ at small error.
* [Stored](../Accuracy/Blocks/Stored.lean) builds a physical program.
  [Syntax](../Accuracy/Blocks/Syntax.lean) checks the order.
  [Exchange](../Accuracy/Blocks/Exchange.lean) relabels actual slots
  and conjugates the control to reverse the order. Thus the same
  construction bounds the attained optimum under either prescribed
  order and under the initial choice.

## A.S3.2. Allocation between channels

[Theorem](../Accuracy/Allocation/Theorem.lean) proves
$MN\sqrt{\varepsilon}\ge b d^2$ for a universal $b>0$ with no order
restriction. It also permits $\varepsilon=0$ in the implication.
The qubit lower bound rules out a finite simulator at that endpoint.

**The quantifiers.** [Assembly](../Accuracy/Allocation/Assembly.lean)
uses a single finite family of histories before the choice of $Z$.
[Types](../Accuracy/Allocation/Types.lean) uses the two colors as
private-sector labels independent of the control. Write $I$ for the
$k$-element index set, $n=k^2=|I\times I|$ and $m=r+u$ for the total
number of erasures, split at the selected slot. Every history uses every
slot once. Summing over named slots consequently counts all possible
positions even when their chronological ordering depends on recorded
outcomes. The selected position is independent of any final test.
[Physical](../Accuracy/Allocation/Physical/) models the query with the
other slots filled by identities. The factorization keeps the erasure
letters coherent and fixes the raw coefficients for the entire
operator-norm ball $\lVert Z\rVert\le 1/2$.

**Channel and comparison tests.**
[Overlap](../Accuracy/Allocation/Overlap.lean) proves
$\Gamma\ge I/2$ and $L^\dagger L=\Gamma$ for the square root in
`eq:alloc-channel`. [Factorial.physical](../Accuracy/Allocation/Factorial/Result.lean)
produces the actual and tilted channels, their Kraus expansions, the
suffix identities and the moment estimates. The main proof counts
prescribed erasures to obtain
$\mathbb E\binom{m}{\ell}\le\binom M\ell p^\ell$.
[Physical.physical](../Accuracy/Allocation/Physical/Result.lean)
independently derives sufficient moments by an exponential tilt.
Both constructions feed [Test.tests](../Accuracy/Allocation/Test/Theorem.lean).
The [comparison tests](AllocationTests.md) cover
`eq:alloc-positive`–`eq:alloc-fourier`, including the estimate
$88N^2\varepsilon+16N\sqrt{\varepsilon}$ on the trace-norm error
of the response. [Markov](../Accuracy/Allocation/Markov.lean)
proves the scalar bound with coefficient $2N^2+N$.

**Recovering the overlap.**
[Raw](../Accuracy/Allocation/Raw.lean) differentiates the polynomial
in $\Gamma$. [Response](../Accuracy/Allocation/Response.lean)
identifies each derivative with a marked physical site after both
inverse square roots have been applied. The target is $(p/n)Z^T$,
so the Gaussian score is $p$. The comparison lemma of A.S2.1 costs
$1024$ times the trace-norm error. [Triple](../Accuracy/Allocation/Triple.lean),
[Gram](../Accuracy/Allocation/Gram.lean) and
[Bank](../Accuracy/Allocation/Bank.lean) bound the sum of marked
operators over any subset of erasure sites by $2(1+m/n)$.
After removing projections, a late insertion vanishes by exact
contraction of the suffix. [Late](../Accuracy/Allocation/Late.lean)
bounds the two projection errors in `eq:alloc-early` together by
$196608 N\sqrt{\varepsilon}$.

**The cut and loss.**
[Cap.exists_test](../Accuracy/Allocation/Cap/Theorem.lean) first
traces out the returned flag and then uses $x\mapsto x/(1+x)$.
It bounds the prefix observable by $3(1+r/n)$ and its normalized
reference trace by $6(1+r/n)r/n$. [Prefix](../Accuracy/Allocation/Prefix.lean)
extends it by the identity on the late registers.
[AtCut](../Accuracy/Allocation/AtCut.lean) compares the two
preparations through their identical effect at the cut.
[Loss](../Accuracy/Allocation/Loss.lean) checks cancellation of the
common terms and the data loss factor $p$, with an error at most
$294912 N\sqrt{\varepsilon}$.

**Closing the bound.** The special tilt by $\sqrt 2$ controls the
summed data coefficients over all possible cuts, a different use of
the tilt from the independent moment proof above.
[Moments](../Accuracy/Allocation/Moments.lean) and
[Closure](../Accuracy/Allocation/Closure.lean) give

$$
p\le 6\cdot10^9 p(1+Mp)/n+491520 N\sqrt\varepsilon
    +1024\cdot65536(N^2\varepsilon+N\sqrt\varepsilon).
$$

The choice $\gamma=\eta=10^{-12}$, $n\ge10^{12}$ and
$p=\gamma n/\max(M,n)$ contradicts $N\sqrt\varepsilon\le\eta p$.
The calculation uses $Mp\le\gamma n$ directly, so it can leave every
physical history at its actual length. [Scale](../Accuracy/Allocation/Scale.lean)
uses $k=\lfloor(d-1)/5\rfloor$. The fixed-error bound controls
$\max(M,n)$ by a constant times $M$ when $M\ge N$.
[Symmetry](../Accuracy/Allocation/Symmetry.lean) handles the opposite
ordering of the budgets. The qubit estimate covers $d<5000001$.
The final three consequences are `bounded`, `minimum_queries` and
`excludes_blocks`. For a fixed budget coefficient $C>0$, the last
one gives a dimension-independent accuracy threshold below which
two consecutive runs cannot attain $C d^2\varepsilon^{-1/3}$.

## A.S4. A deterministic two-sided correction

[Theorem](../Accuracy/TwoSidedCorrection/Theorem.lean) uses
$t=1/L$ and a dimension-independent lower threshold for the integer
$L$. The early batch uses $n=d^2L$ ordinary calls to $\mathcal B$.
Then $m\le (2d^2-d)L$ receiver ports are sent through $\mathcal A$.
The late batch has $n+1$ ordinary calls to $\mathcal B$, including
the live input. The bound is

$$
m+2n+1\le (4d^2-d)L+1,\qquad
\mathrm{error}\le C L^{-3}.
$$

The threshold, $C$ and the constant in
$Q_d(\varepsilon)\le C' d^2\varepsilon^{-1/3}$ can all be read
from [Parameters](../Accuracy/TwoSidedCorrection/Parameters.lean).
The threshold simultaneously controls the port profile and the
invertibility of the physical preparation Gram matrix.

### Port resource and products

* For `eq:two-W` and `eq:two-singular`,
  [PortSector](../Accuracy/TwoSidedCorrection/PortSector.lean),
  [PortTrace](../Accuracy/TwoSidedCorrection/PortTrace.lean) and
  [PortDimension](../Accuracy/TwoSidedCorrection/PortDimension.lean)
  use the shared [Young diagram machinery](../QuantumSwitch/Young/).
  The support projections are resolved by their spectra and traces.
  [PortPolar](../Accuracy/TwoSidedCorrection/PortPolar.lean) extends
  the resulting partial isometry on an output space of sufficient
  dimension.
* [ProfileBox](../Accuracy/TwoSidedCorrection/ProfileBox.lean) and
  [SineProfile](../Accuracy/TwoSidedCorrection/SineProfile.lean)
  implement the separated rows and the sine profile. The sixth-moment
  estimate includes the endpoint at the first site.
  [WeylRatio](../Accuracy/TwoSidedCorrection/WeylRatio.lean)
  keeps the signs in the two harmonic sums until subtraction.
  [PortResource](../Accuracy/TwoSidedCorrection/PortResource.lean)
  combines variation and loss at the boundary, then chooses a
  single number of ports. [PortWitness](../Accuracy/TwoSidedCorrection/PortWitness.lean)
  states `eq:two-Z` and `eq:two-moments` for that same readout,
  both normalized states, the full fourth moment and the conjugate
  tensor-power rotation.
* For `eq:two-products` the proof of
  [CubeExpansion](../Accuracy/TwoSidedCorrection/CubeExpansion.lean)
  derives the six permutation terms directly from unitary invariance.
  [PermutationGram](../Accuracy/TwoSidedCorrection/PermutationGram.lean)
  gives an explicit inverse and coefficient bounds when $d\ge3$.
  The [entrywise estimate](../Accuracy/TwoSidedCorrection/BlockMoment.lean)
  covers $d=2$, where that Gram matrix is singular.
  [ContractionOperators](../Accuracy/TwoSidedCorrection/ContractionOperators.lean)
  preserves the order of the two cycles.
  [ProductChains](../Accuracy/TwoSidedCorrection/ProductChains.lean)
  allows different ancillary spaces between insertions.

### Cancellation and normalization

Write $P=VV^\dagger$, $G=HP-PH$ and
$G_2=PHPH-HPHP$. The exact identities in
[Generators](../Accuracy/TwoSidedCorrection/Generators.lean) include

$$
(GPH+G_2P)P=0,\qquad G^2P=-PH(I-P)HP .
$$

These prove the cancellation in the perpendicular space and retain
the signed return term in the range of $V$. The $H^2$ and linear
expectations cancel by the port moments. The remaining second-order
numerator is $V(R-I)/2$.
[Ideal](../Accuracy/TwoSidedCorrection/Ideal.lean) and
[Normalization](../Accuracy/TwoSidedCorrection/Normalization.lean)
prove the inverse-square-root estimate and the cancellation of this
term. They also verify the isometry equation for the normalized
preparation.

The proof of the uniform remainder uses a factored series.
[Exponential](../Accuracy/TwoSidedCorrection/Exponential.lean)
writes $e^A=I+A+A^2/2+A T A^2$ with
$\lVert T\rVert\le e^{\lVert A\rVert}$. After compression, the
left edge is first order and the two factors on the right give
second order. [Taylor](../Accuracy/TwoSidedCorrection/Taylor.lean)
includes both exterior corrections and bounds each discarded term.
This is an alternative summation of the terms in `eq:two-expand`
and `eq:two-estimated`. It requires only a constant bound on the
uncompressed generator. In particular it would be invalid to infer
$\lVert H\rVert=O(t)$ from the port moments alone.

### Implementing both estimates

The [early program](../Accuracy/TwoSidedCorrection/EarlyProgram.lean)
retains the Choi registers. It uses the first-row projection with
the absolute choice $K=32$. The shared
[row trace bound](../QuantumSwitch/Young/Trace.lean) controls the
[excluded probability](../Accuracy/TwoSidedCorrection/CutoffTail.lean).
The [compression estimate](../Accuracy/TwoSidedCorrection/Cutoff.lean)
keeps the middle projection in `eq:two-middle`. The variance
estimate applies after appending the resource.
[Preparation](../Accuracy/TwoSidedCorrection/Preparation.lean) and
[NormalizerNaturality](../Accuracy/TwoSidedCorrection/NormalizerNaturality.lean)
check that moving the private dilation record past the normalizer
gives the same physical operation.

The [late estimator](../Accuracy/TwoSidedCorrection/SwapEstimator.lean)
uses swaps with the other outputs of the same isometry.
[ClippingCompression](../Accuracy/TwoSidedCorrection/ClippingCompression.lean)
bounds the bias and variance through the reflection symmetry of
the resource. The estimator and the live projection may fail to
commute. [ProgramComparison](../Accuracy/TwoSidedCorrection/ProgramComparison.lean)
keeps their order in each quadratic term.
[FixedAmplitude](../Accuracy/TwoSidedCorrection/FixedAmplitude.lean)
then proves the error estimate in `eq:two-C` for every fixed
isometry $V$ with a constant independent of its choice.

### From a common amplitude to the channel

[RecordAlignment](../Accuracy/TwoSidedCorrection/RecordAlignment.lean)
and [CommonProjection](../Accuracy/TwoSidedCorrection/CommonProjection.lean)
retain the two logical environments and match the residual record
between controls. The zero-control amplitude is exact. The
one-control comparison uses the isometric readout and the common
amplitude estimate. The auxiliary factor $I+H$ enters when this
overlap is evaluated.

[JointError](../Accuracy/TwoSidedCorrection/JointError.lean)
proves `eq:two-joint-error` for an arbitrary reference. If
$\lVert K_0-S_V\rVert\le a$, the positive residual channel has
effect $I-K_0^\dagger K_0$ of norm at most $2a$. Both sandwich
differences together cost at most $2a$ more in trace norm.
This uses the squared norm of the residual amplitudes. A bound on
the residual vector alone would lose the cubic error estimate.
[BatchBound](../Accuracy/TwoSidedCorrection/BatchBound.lean) passes
the uniform bound through the common-isometry integral and traces
the two logical environments.
[QueryOrder](../Accuracy/TwoSidedCorrection/QueryOrder.lean)
exhibits a physical circuit with the required three blocks.
The chosen integer
$L=\max(L_0,\lceil(C/\varepsilon)^{1/3}\rceil)$ yields the bound
for the attained minimum.
