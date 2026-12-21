# Cross-check of the accuracy note

I compared the statements in Draft 2 with the Lean definitions and the
proofs that supply their hypotheses. This is a source-level review.
Separate build checks in the verification modules record transitive
axiom dependencies. I worked on the port construction in Section 2,
the physical erasure interface and the direct first-return argument
in S2.1, and the prefix cap, factorial moments, single-mark probability
and Haar identities in S3.2.
The discussion of those contributions records interface and hypothesis
checks. It should not be read as an independent second proof of my own
work.

## Common model

[Switch.lean](../QuantumSwitch/QueryComplexity/Switch.lean) takes a finite
inventory of $M$ and $N$ slots in one circuit. Each slot of a given type
receives the same CPTP map. The circuit can choose the next slot using
classical outcomes. The circuit and the inventory precede the universal
quantification over the two maps. The complete error test includes
finite references. `OneFeasible` imposes $N=1$ and charges $M+1$.
[Provider.lean](../QuantumSwitch/QueryComplexity/Provider.lean) charges
only the provider's physical calls. [Dilation.lean](../QuantumSwitch/QueryComplexity/Dilation.lean)
fixes the canonical Haar law on an environment of size $d^2$.
The same hidden draw supplies both calls. An arbitrary intervening CPTP
map may use the first environment and retain any finite memory. The
error is tested after integration.

## S2.1, the score obstruction

I checked `lower.tex` lines 6–410 against [Score](../Accuracy/Score),
[Cut](../Accuracy/Cut), and the physical interface described in
[Erasure.md](Erasure.md).

* The analytical statement `Score.lower` accepts fixed homogeneous
  coefficient arrays and estimates on every scale $0<p\le 1/8$. A
  count bound, a degree bound and the existence of a physical success
  array are real requirements of that statement. They are discharged
  in the circuit application. `Erasure.score` exposes just the
  three inequalities in the note, a fixed input of mass in $[1/3,1]$,
  and the dimensions and parameter range. The private erasure
  letters remain coherent within each dephased pattern.
* The proof uses $E=(p/2)(3I+X+X^*)$ with $\|X\|\le1/2$ and
  $K=U^T\sqrt{I-E}$. `Score.erasure_bounds` and `Score.test_sqrt`
  ensure that every sampled test falls in the admitted family.
  This permits integration by parts in raw complex Gaussian coordinates.
  This first route bypasses the change of variables from flat volume on $K$ to flat
  volume on $K^*K$ in lines 150–198. The cutoff mass and derivative
  estimate are proved in `CutoffMass` and `ScoreMatrix`. No
  smoothness of the physical implementation is assumed. Reversing and
  scaling the direction in the note gives the target
  $wp(1-k^{-2})/2$ in `Score.target_score`.
* The [physical score calculation](ScoreDirections.md) gives the same
  obstruction in the original matrix variable. It includes differentiation
  under the Haar average for arbitrary continuously differentiable
  responses. The weighted trace estimate also controls the centered
  error before removing its scalar part.
* A [second measure construction](ScoreDensity.md) proves the flat
  volume formula, conditional Haar law and smooth cutoff estimate.
  It applies the pointwise low-spectrum hypothesis before integration.
  [ScorePhysical](../Verification/ScorePhysical.lean) checks that
  the density argument ends at the same physical theorem and never
  invokes the earlier query lower bound.
* The monomial Gram matrix in `Score.HaarGram` and the reduction
  in `Score.Kernel` handle dependent columns without an independence
  premise. The variation of the success and erasure factors has
  opposite signs. The inverse factors, low Bell test, high spectral
  cutoff and centered lost mass occur in `Transport`, `Physical`,
  `Overlap`, `Threshold` and `Budget`. The high test uses only a
  maximally mixed reference paired with arbitrary record states.
* The proof takes $\ell=\max(n,k^2)$ as a numerical upper bound on
  the actual degrees and the expected erasure count. Thus additional
  physical padding to $\ell$ after the prescribed dummy calls is
  unnecessary. `Parameters.obstruction` fixes absolute cutoffs before
  the dimension and budget. `Score.lower` removes the maximum using
  $\varepsilon\le(\mathrm{rate}(c_0)/2)^2$.
* The direct proof in [Direct](../Accuracy/Erasure/Direct/Theorem.lean)
  starts from a provider satisfying the joint guarantee. It uses a
  codimension-one code and resets the measured complement to a code
  vector. It applies the waiting-input intervention on every history.
  It derives the two normalized branch amplitudes, the product marginal
  and the minus probability required by `Erasure.late`. The off-code
  and orthogonal-line tests of the first return have separate additive
  errors $\varepsilon$. The direct conclusion covers $d\ge3$ and
  sufficiently small errors for every common draw law. The all-error
  statement in S2.2 has a second proof through the ABA implication.

Checks are in [Verification.Score](../Verification/Score.lean),
[Verification.Erasure](../Verification/Erasure.lean) and
[Verification.DirectDilation](../Verification/DirectDilation.lean).

## S2.2 and the upper construction

I checked `upper.tex` and `lower.tex` from line 412 against
[OneQuery.lean](../Accuracy/OneQuery.lean),
[OneCut.lean](../Accuracy/Cut/OneCut.lean) and
[Ports.lean](../Accuracy/Upper/Ports.lean).

* `OneQuery.circuit` bounds $M$ itself. The proof cuts a general
  classically controlled circuit at the unique other query via
  `Cut.exists_routes`. It does not assume a fixed cut time or a
  preceding nonempty block. `Routes.front_tests` uses the flag tests
  on the visible input and the corrected-unitary transfer
  `Routes.decoupled` on the private registers. The note's additional
  Bell projection on control 1 is checked separately in
  [OneControl.lean](../Accuracy/Cut/OneControl.lean).
  The joint error hypotheses are supplied by the original circuit in
  all these comparisons.
* Large dimensions use $k=d-3\ge2$ and three reserved symbols.
  The remaining dimensions $2,3,4$ use `Cut.mixed_product`.
  `Cut.fixed` and the strict positivity of the query counts cover
  errors above the score threshold up to and including $1/4$.
  `OneQuery.uniform` obtains both finite minima and derives the
  dilation lower bound via `toSwitch`. This uses the stronger $M$
  estimate and loses no additive constant.
* The resource construction checks the sine profile on shifted row
  intervals, the normalization on a single positive-weight size
  sector, the support inverse in the measurement, and the fidelity
  sum over addable boxes. The Young-diagram calculation uses the
  last-port eigenspaces and normalized partial trace directly.
  `Port.accurate_central` transfers the fidelity to a complete error
  bound. The dilation program includes a live first query and the
  port batch. The switch uses a stored mixed program and a single
  unconditional other query, retaining coherence in the off-diagonal
  control blocks. Both integer budgets are
  $1+d(d+1)\lceil\pi/\sqrt\varepsilon\rceil/2$.
* The uniform constants precede $d$ and $\varepsilon$. Every
  $d\ge2$ is admitted, including dimensions that are not powers of two.

Checks are in [Verification.OneQuery](../Verification/OneQuery.lean)
and [Verification.PortUpper](../Verification/PortUpper.lean).

## S3.1, two consecutive blocks

I checked all of `blocks.tex` against [Cut.Order](../Accuracy/Cut/Order.lean),
[Cut.Simulation](../Accuracy/Cut/Simulation.lean), and
[Blocks.Theorem](../Accuracy/Blocks/Theorem.lean).

* `Consecutive` recurses under every branch until the first query.
  That query determines the prescribed order for the rest of the
  history. The branch instrument can act on the input target and
  control. For a prescribed order the first query of the second
  label requires zero remaining slots of the first label.
* `Routes.control` and `Routes.averaged` use the same cut for every
  test unitary. They give the $8\sqrt\varepsilon+2\varepsilon$
  estimate as a sum over disjoint history records. They need no
  order assumption on later queries. The records keep the actual
  variable run lengths. This directly permits a different private
  space on each history. [Selection](../Accuracy/Cut/Selection.lean)
  checks that the unnormalized branch weight on the Bell input is
  independent of the channels. [Choice](../Accuracy/Blocks/Choice.lean)
  uses the first order if its weight on control zero is at least
  $1/3$. Otherwise it transfers the weight of the other order to
  control one, losing at most $1/6$.
* For $d\ge3$, [History](../Accuracy/Blocks/History.lean) and
  [Emission](../Accuracy/Blocks/Emission.lean) retain all physical
  records of the selected label, use $k=d-1$, and compare the
  selected return to the full positive sum. The upper bound on the
  outside-code test includes the entire ideal erasure probability.
  The branch factor enters via the success mass. The final
  application of the score estimate uses $20\sqrt\varepsilon$ for
  the private decoupling error.
* For $d=2$, the identification of the full data space is an
  equivalence. There is no independent erasure level.
  [Tests](../Accuracy/Blocks/Tests.lean) uses both annihilating
  projectors, with the second squared norm $1+|z|^2$.
  [Observed](../Accuracy/Blocks/Observed.lean) keeps the no-decay
  amplitude. Its squared norm has a factor two to remove the
  normalized Bell input weight. The proof compares the two reference
  populations and bounds the discarded mass by $q(1-|z|^2)$.
  Neither basis input is assigned the Bell branch weight.
  [Circle](../Accuracy/Blocks/Circle.lean) proves orthogonality and
  monotonicity for the actual polynomial coefficients.
  [Compare](../Accuracy/Blocks/Compare.lean) applies the radial
  error constant 50 at $1-r^2=1/(6q)$ and at the unit circle.
  Positivity of both label counts justifies division by $q$.
  The bound is $q\sqrt\varepsilon\ge1/3600$.
* [Lower](../Accuracy/Blocks/Lower.lean) uses the fixed-error theorem
  on the rest of the interval through $1/4$.
  [Upper](../Accuracy/Blocks/Upper.lean) gives a syntactically ordered
  circuit for each direction. The order exchange includes the input
  and output control flips. `Blocks.uniform` takes one positive
  lower constant before all three choices of order, dimension and
  error. Its cost is an attained minimum and the upper constant is
  $\pi+2$. The audit is [Verification.Blocks](../Verification/Blocks.lean).

## S3.2, allocation in unrestricted circuits

I compared `allocation.tex` with the physical construction, the tests
and the final scalar argument in [Allocation](../Accuracy/Allocation).
The statement `Allocation.allocation` in
[Theorem](../Accuracy/Allocation/Theorem.lean) quantifies one positive
constant before the circuit, the dimension, the two budgets and the
error. The only circuit requirement is the original switch simulation
guarantee. The domain $d\ge2$, $0<\varepsilon\le1/4$ comes from
`setup.tex`. The Lean obstruction includes $\varepsilon=0$ as well.

* The [assembly](../Accuracy/Allocation/Assembly.lean) first exchanges
  labels and the control when necessary. For $d\ge5000001$ it uses
  $k=\lfloor(d-1)/5\rfloor$, $n=k^2$ and
  $p=10^{-12}n/\max(M,n)$. All five orthogonal sectors and the
  additional state fit by [Scale](../Accuracy/Allocation/Scale.lean).
  The construction runs the original $M$ queries and uses
  $Mp\le10^{-12}n$ wherever the proof needs the budget. The temporary
  constraint $N\varepsilon\le1$ follows in the small-product case.
  Bounded dimensions use the qubit obstruction. The fixed-error bound
  controls the ratio of $\max(M,n)$ to $M$.
* [Physical.Positive](../Accuracy/Allocation/Physical/Positive.lean)
  sums positive operations over all single marked slots, using the
  factor $4N$. [SharpPositive](../Accuracy/Allocation/Test/SharpPositive.lean)
  verifies the exact weight and the paper's $eN$ comparison, including
  $N=1$. [MarkedClose](../Accuracy/Allocation/Test/MarkedClose.lean)
  gives the endpoint correction $(2N^2+N)4\varepsilon$. The position
  is a physical slot label. The order in which labels are queried may
  vary with each outcome.
* [Residual](../Accuracy/Allocation/Test/Residual.lean) uses the
  [Haar second moment](../Accuracy/Allocation/Test/HaarX.lean) with
  an arbitrary finite memory. The rejected mass averages to
  $k/(k+1)$ times the squared residual. The completed phase probe and
  its reset comparison give $p Z^T/(2n)$ for the first Fourier
  coefficient by [HaarPhase](../Accuracy/Allocation/Test/HaarPhase.lean).
  The same module proves equality with half the four-point expression
  used in the main proof. This accounts for $p Z^T/n$ in
  [Tests](../Accuracy/Allocation/Tests.lean), including the transpose.
  [Test.Theorem](../Accuracy/Allocation/Test/Theorem.lean) supplies all
  six estimates. Its response error is bounded by
  $88N^2\varepsilon+16N\sqrt\varepsilon$.
* [Factored](../Accuracy/Allocation/Physical/Factored.lean) chooses
  the coefficients before the unknown overlap $Z$ varies over the
  norm ball. The local Gram estimate retains the coefficient
  $2(1+r/n)$. [Cap](../Accuracy/Allocation/Cap/Theorem.lean) applies
  the positive contraction $A(I+A)^{-1}$ and gives the two bounds
  $3(1+r/n)$ and $6(1+r/n)r/n$. [Replace](../Accuracy/Allocation/Physical/Replace.lean)
  proves the stopped expectation equality by tracing the suffix.
  The observable uses the earlier private records, and the subsequent
  records are summed. [Loss](../Accuracy/Allocation/Loss.lean) cancels
  the common contribution and uses $1-a^2=p$.
* [Factorial](../Accuracy/Allocation/Factorial/Result.lean) bounds
  simultaneous erasures in any specified set of labelled slots by
  $p^{|S|}$ under adaptive ordering. It passes through binomial moments
  to the weighted second moments at the possible cuts. A separate
  [boosted physical channel](../Accuracy/Allocation/Physical/Boost.lean)
  bounds the tilted sum of the retained data weights. The final theorem
  `experiments` uses the factorial route. `experiments_tilted` checks a
  second way to bound the moments.
* [Closure](../Accuracy/Allocation/Closure.lean) proves the obstruction
  with finite constants and no asymptotic premise. The unconditional
  top-level theorem discharges `Experiments` with actual simulators.
  `bounded`, `minimum_queries` and `excludes_blocks` give the bounded
  smaller budget, the $\varepsilon^{-1/6}$ consequence and exclusion
  of two consecutive blocks at the proposed three-block cost.

The audits are [Allocation](../Verification/Allocation.lean),
[Factorial](../Verification/Factorial.lean),
[HaarX](../Verification/HaarX.lean),
[HaarPhase](../Verification/HaarPhase.lean) and
[SharpPositive](../Verification/SharpPositive.lean).

## Draft 2 S6.1, separation and the earlier figure

[Draft 3 S6.1](ReviewOptimal.md) strengthens the following comparison to matching bounds in both variables. Its new figure plots the optimal powers. The account below concerns the original estimates and their crossover.

I checked `separation.tex` against [Bounds](../Accuracy/Separation/Bounds.lean),
[Ratio](../Accuracy/Separation/Ratio.lean) and
[Crossover](../Accuracy/Separation/Crossover.lean).
`Dimension` ranges over all natural numbers at least two. The
conversion from extended naturals to real costs is accompanied by
finiteness proofs on the stated interval. `lower_bounds` takes the
minimum of the two positive absolute constants before taking the
maximum of the two scales. The exponents of $d$ and $1/\varepsilon$
are respectively $(2,1/4)$ and $(4/3,1/3)$ for the lower bounds,
and $(2,1/3)$ for the upper bound.

`fixed_dimension` is a right-hand $\Theta$ statement at zero.
`dimension_ratios` proves positivity of the dilation cost and a single
uniform constant. `ratio_bound` also proves boundedness of the range,
so the real supremum in `uniform_ratio` has its intended meaning.
The crossover at $\varepsilon=d^{-8}$, both inequalities at equality,
the exact ratio of the upper and lower scales, and the four powers
plotted against $x$ are covered by `crossover`, `scale_gap` and
`graph_powers`. These compare the bounding scales. No equality for
the unknown optimal cost is asserted. See
[Verification.Separation](../Verification/Separation.lean).

I found no changed dimension restriction, missing endpoint, or
conditional premise in the final S2.1, S2.2, S3.1, S3.2 and S6.1 interfaces beyond
the hypotheses in Draft 2. The alternate proof routes above matter
when distinguishing verification of the results from verification of
each intermediate displayed equation.
