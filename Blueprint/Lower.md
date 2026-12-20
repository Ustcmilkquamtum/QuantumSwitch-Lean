# Accuracy note, Section 5

The source is the [pinned Draft 2](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/680d2b8a954161b2c81d67cceb33be5911af31be/docs/accuracy/accuracy-note.tex).
The numbering below follows [the source inventory](sources.json).
The common [circuit model](../QuantumSwitch/Circuits/Basic.lean) permits
arbitrary finite quantum memory and classical histories. The error
[CompleteBound](../QuantumSwitch/Channels/CompleteBound.lean) tests every
input state with every finite reference. All query counts include dummy
calls. Write $q=M+N$.

| Source | Checked conclusion | Unfolded audit |
| --- | --- | --- |
| A.S5.1 | [mixed_response_lower](../Accuracy/Lower/QubitBound.lean) gives a positive absolute lower bound on $MNq\varepsilon$. | [QubitBound](../Verification/QubitBound.lean) |
| A.S5.2 | [frame_bound](../Accuracy/Lower/Frame/Result.lean) gives $q\ge c\max(d^2,d^{4/3}\varepsilon^{-1/3})$. | [Frame](../Verification/Frame.lean) |
| A.S5.3 | [rare_bound](../Accuracy/Lower/Rare/Result.lean) gives $q\ge c d^2\varepsilon^{-1/4}$. | [Rare](../Verification/Rare.lean) |
| A.S5.4 | [encoded_family](../Accuracy/Lower/Encoded/Result.lean) constructs the promised-family simulation with the stated integer budget. | [Encoded](../Verification/Encoded.lean) |

The first three statements quantify over all deterministic QC–CC
simulators. In the fourth statement the simulator may use the encoding,
the reset and the activation probability. Its choice still precedes the
unknown active channels.

## A.S5.1

The [plan](../Accuracy/Lower/Plan.lean) and [ordered responses](../Accuracy/Lower/Ordered.lean)
retain distinct query names. They separate a mixed response into its two
possible temporal orders. The [mixed coefficient](../Accuracy/Lower/Mixed.lean)
uses real and imaginary diameters at complete dephasing. The formal
[Bernstein estimate](../Accuracy/Lower/Bernstein.lean) follows from a
holomorphic lift and a disk estimate. It uses the absolute factor
$e^2+1$ per derivative. The [entrywise bound](../QuantumSwitch/Channels/Entry.lean)
and the coefficient calculation also allow slack in numerical constants.
Only a positive absolute constant is required in the conclusion.

The [stopping argument](../Accuracy/Lower/Stopped.lean) and the
[scaled perturbation](../Accuracy/Lower/Scaled.lean) bound each order
before they are combined. Exact projection onto the requested line occurs
in the coefficient calculation itself. The [qubit conclusion](../Accuracy/Lower/QubitBound.lean)
uses the omission and restriction lemmas from [Section 2](Exact.md).
It also covers zero error, which contradicts the positive lower bound.

## A.S5.2

1. [Dimension restriction and the protocol estimate](../Accuracy/Lower/Frame/ProtocolBound.lean)
   use $k=\lfloor d/6\rfloor$. The [alternating schedule](../QuantumSwitch/Circuits/Schedule.lean)
   produces a single purified comb for all pairs of input channels. The
   physical time count is $n=2\max(q,k^2)$. This reduction uses the exact
   code dimension before building the stage and color channels.
2. The [record metric](../Accuracy/Lower/Frame/Metric.lean),
   [physical channel](../Accuracy/Lower/Frame/Channel.lean) and
   [ideal diagram](../Accuracy/Lower/Frame/IdealDiagram.lean) account for
   both orders and their shared private indices. The ideal response is
   $|I|(k^2-|I|)^2/k^6$, where $I$ is the active square of pairs.
3. The proof of [the ordered sum bound](../Accuracy/Lower/Frame/DyadicClose.lean)
   uses disjoint dyadic intervals. [Causal directions](../Accuracy/Lower/Frame/Direction.lean)
   and the [frame comparison](../Accuracy/Lower/Frame/Guarantee.lean)
   give a uniform error scale $\sqrt{n^3\varepsilon}/k^2$. Throughout this
   directory a matrix bound of size $B$ is a bound on the **squared**
   operator norm.
4. The abstract [sampling law](../Accuracy/Lower/Frame/Law.lean) isolates
   the finite list of identities used by [the protocol proof](../Accuracy/Lower/Frame/ProtocolBound.lean).
   [GaussianLaw](../Accuracy/Lower/Frame/GaussianLaw.lean) constructs the law
   from independent circular complex Gaussians. In particular the top-level
   conclusion has no sampling or integration-by-parts hypothesis.
5. The formal choices are $k\ge200$, $h=\lfloor k/100\rfloor$ and Gaussian
   amplitude $1/(64k)$. The same Gaussian entries are [reindexed](../Accuracy/Lower/Frame/GoodSet.lean)
   for the square operator bound and for the rectangular singular value
   bound. [Euclidean mollification](../Accuracy/Lower/Frame/Mollify.lean)
   supplies a [cutoff](../Accuracy/Lower/Frame/Cutoff.lean) of mass at least
   $1/2$. Lean keeps this mass in the estimates and integrates the
   [weighted score](../Accuracy/Lower/Frame/GaussianScore.lean) against
   the original Gaussian. This avoids dividing by a vanishing cutoff.
   The [projection derivative](../Accuracy/Lower/Frame/DifferentiateProjection.lean)
   and [Wirtinger formula](../QuantumSwitch/Gaussian/Wirtinger.lean) are
   proved in the matrix coordinates used in the response.
6. The resulting inequality is
   $1/160000\le3072\sqrt{n^3\varepsilon}/k^2+16Kk^2\varepsilon$
   with [an explicit absolute K](../Accuracy/Lower/Frame/GaussianCost.lean).
   [The cubic estimate](../Accuracy/Lower/Frame/Cubic.lean) and
   [dimension bridge](../Accuracy/Lower/Frame/FrameBridge.lean) use A.S5.1
   for bounded dimensions and the [paper lower bound](../Paper/Lower/Quadratic.lean)
   at error $1/4$ for padding.

## Shared Haar calculations

The right derivatives are defined using [Givens rotations](../QuantumSwitch/Haar/Givens.lean).
The [complex directional rules](../QuantumSwitch/Haar/Derivative.lean)
and [adjoint identity](../QuantumSwitch/Haar/Operator.lean) are proved
from the real rotation paths and Haar invariance. Finite sums and
products give the derivatives of the physical amplitudes. The
[frequency bound](../QuantumSwitch/Haar/Bernstein.lean) handles a finite
phase sum with scalar or vector coefficients.

For the interference term the formalization first evaluates swap
moments by integration by parts, then uses
[composition and pullback](../QuantumSwitch/Haar/SwapComposition.lean)
to control the two Gram matrices together.
[gram_cross](../QuantumSwitch/Haar/Purity.lean) gives the normalized
lower bound $1-2(r/k)^2$ for $r\ge2$. This explicit estimate is used
alongside the [two-variable adjoint bounds](../QuantumSwitch/Haar/Controls.lean)
and the [joint row and column event](../Paper/Lower/Environment/Random.lean).
Only the two original Haar frames enter the exceptional event.

## A.S5.3

The [schedule](../Accuracy/Lower/Rare/History.lean) uses $k=\lfloor d/16\rfloor$.
Four enabled subsets and four bit strings are kept coherently. The
[causal test](../Accuracy/Lower/Rare/Causal.lean) is on the full state
before the selection of the visible bits. In particular no assumption of
causality after postselection is made.

* The [activation cutoff](../Accuracy/Lower/Rare/Truncated.lean) and
  [polynomial extraction](../Accuracy/Lower/Rare/Extraction.lean) keep
  track of both bidegrees. The [replacement calculation](../Accuracy/Lower/Rare/Substitution.lean)
  includes the clean-to-replacement amplitude factors.
* The openings have two named vacancies. The [Gram comparison](../Accuracy/Lower/Rare/Compare.lean)
  uses the [actual clean lists](../Accuracy/Lower/Rare/PhysicalWindow.lean)
  and [charges the discarded weight](../Accuracy/Lower/Rare/PatternLoss.lean)
  after changing the two flags. The common Haar penalty is integrated
  [once for the four losses](../Accuracy/Lower/Rare/Exceptions.lean).
* [The past-record calculation](../Accuracy/Lower/Past/Reverse.lean) treats
  the first success and repeated successes separately. Its finite bound
  contains $m p^2/k^2$, $\sqrt\varepsilon$ and $n^2 2^{-k}$. Here $m$
  denotes the activation cutoff and $n$ the number of physical times.
  [The transfer](../Accuracy/Lower/Rare/Transfer.lean) uses weighted Cauchy
  inequalities pointwise before [integration](../Accuracy/Lower/Rare/Balance.lean).
* [Small constants](../Accuracy/Lower/Rare/Small.lean) are chosen before
  the dimensions. With $q_0=\max(q,k^2)$, the choices are
  $p=\gamma k^2/q_0$, $r=\lfloor\delta k\rfloor$,
  $m=\lceil32\gamma k^2\rceil$ and $j=\lfloor\tau r\rfloor$.
  The [rounded estimates](../Accuracy/Lower/Rare/Fits.lean) and
  [three tail bounds](../Accuracy/Lower/Rare/TailBudget.lean) hold uniformly
  for $k^2\le q_0\le k^4$. [The finite contradiction](../Accuracy/Lower/Rare/Budget.lean)
  gives a positive lower bound on $q_0^4\varepsilon/k^8$.
  [Quartic](../Accuracy/Lower/Rare/Quartic.lean) uses the dimension-uniform
  cubic theorem both for small dimensions and for larger budgets.

## A.S5.4

The [oracle](../Accuracy/Lower/Encoded/Oracle.lean) accepts arbitrary active
channels. Its Kraus-independence theorem covers any finite purification of
the active part. The [common reset](../Accuracy/Lower/Encoded/Reset.lean)
is a channel on the entire input space and can prepare any fixed code state.
The [physical lift](../Accuracy/Lower/Encoded/Lift.lean) preserves the two
counts and measures the control on the complementary outcome.

A [tunable query](../Accuracy/Lower/Encoded/TapInstrument.lean) retains the
coherence between enabled sets even on the inactive outcome.
[The four branch identities](../Accuracy/Lower/Encoded/Split.lean) are
equalities on all matrices. The [conditional program decoder](../Accuracy/Lower/Encoded/Program/Decoder.lean)
uses two independently prepared lists, a pair of controlled Bell
contractions and a row cutoff. The
[decoder error](../Accuracy/Lower/Encoded/Program/DecoderBound.lean)
uses cancellation of the linear term in the Kraus expansion of the
failure branch. It gives an error of order $\tau^2$ plus an exponentially
small term for $\tau=p^2/(1-2p+2p^2)$. [Uniform](../Accuracy/Lower/Encoded/Uniform.lean)
also covers the range in which $p$ is too large for this decoder.
[KnownBudget](../Accuracy/Lower/Encoded/KnownBudget.lean) checks the final
budget comparison when $q/q_0$ is bounded below and $q_0\le k^4$.

### Preparation order

The final [circuit](../Accuracy/Lower/Encoded/CodeCircuit.lean) first
collects [both program banks](../Accuracy/Lower/Encoded/TwoBanks.lean).
Each collection is an actual finite query tree with a
[binomial failure bound](../Accuracy/Lower/Encoded/Binomial.lean).
It then performs the two live tests. The
[spectator identities](../Accuracy/Lower/Encoded/Spectator.lean)
hold separately for each outcome. Consequently
[live_programs](../Accuracy/Lower/Encoded/LivePrograms.lean) proves that
carrying the prepared state through both tests gives the same channel
as applying the decoder with that state on the remaining branch.
The order in the constructed tree agrees with the manuscript.
