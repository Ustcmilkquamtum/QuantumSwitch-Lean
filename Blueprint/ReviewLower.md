# Independent review of the accuracy note, Section 5

I compared the [pinned Draft 2](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/680d2b8a954161b2c81d67cceb33be5911af31be/docs/accuracy/accuracy-note.tex)
with the statements and proof dependencies of A.S5.1–A.S5.4. This
review tracks the mathematical hypotheses and the order of the
quantifiers. The verification modules separately check Lean's
transitive axiom dependencies. [Lower.md](Lower.md) lists the main
theorems and the intermediate estimates. Line references below use the
split TeX files of Draft 2.

## Common convention

A [query tree](../QuantumSwitch/Circuits/Basic.lean) has a fixed inventory
of distinct slots. Each branch can select a different next slot. The
[simulation predicate](../QuantumSwitch/QueryComplexity/Switch.lean)
places the simulator outside the quantifiers over the two channels.
Each name of one type receives the same channel in this predicate.
Distinct fillings are available inside an expansion of the circuit map.
[CompleteBound](../QuantumSwitch/Channels/CompleteBound.lean) quantifies
over finite references and joint states, with the factor $1/2$ in
trace distance. The tests below use the same finite-reference guarantee.

## A.S5.1 — complete dephasing

I checked the mixed-response argument in `qubit.tex`, lines
8–89. The project now has two checked proofs with separate
constants. The [sharp version](../Verification/SharpQubit.lean)
checks the two numerical factors in the manuscript and differentiates
the fully tilted contraction.

### Sharp version

* [Private](../Accuracy/Lower/Sharp/Private.lean) bounds both the
  total wrong-basis probability and the minus-control probability by
  $\varepsilon$. It uses a Hadamard on each side of the simulator
  for the second test. The difference of the two retained private
  vectors has norm at most $4\sqrt\varepsilon$.
* [Disk](../Accuracy/Lower/Sharp/Disk.lean) uses the full Gram
  matrix on the closed disk. Its triangular factorization includes
  the singular boundary. Every factorization has the same visible
  action. [Entry](../Accuracy/Lower/Sharp/Entry.lean) uses two
  orthogonal reference flags and a contraction pairing two conjugate
  entries to obtain the sharp bound $2\varepsilon$.
* For a diameter polynomial of degree $m$, the
  [quadrature](../Accuracy/Lower/Sharp/Grid.lean) on the $2m$ roots
  of $-1$ has positive weights
  $|\sum_{j=0}^{2m-1}z^j|^2$. The moment of $z^s$ is
  $2m(2m-2s)$ for $0\le s\le 2m$. The
  [derivative certificate](../Accuracy/Lower/Sharp/Bernstein.lean)
  applies this identity to the real diameter on the circle, giving
  the exact Bernstein coefficient $m$. The
  [two-axis derivative](../Accuracy/Lower/Sharp/Wirtinger.lean)
  extracts the complex mark. [Orders](../Accuracy/Lower/Sharp/Orders.lean)
  realizes the sum of ordered marks as matrices on the recorded
  histories, including their adjoints.
  [Sharp.mixed_exact](../Accuracy/Lower/Sharp/Theorem.lean)
  gives the mixed derivative identity and both inequalities in line
  34, with the intervening supremum over the entire bidisk.
* [Budget](../Accuracy/Lower/Sharp/Budget.lean) and
  [Stopping](../Accuracy/Lower/Sharp/Stopping.lean) propagate the three
  marked amplitudes on the adaptive tree. After factoring out the
  normalization, the squared-norm cost per later call is bounded
  by $5\sum_{k<m}(1+|z|^2)^k\le 5m(e-1)<9m$. This gives the stated
  $9mn$ on the whole visible and private output for either orientation.
  This proof sums the histories recursively in place of introducing
  a separate stopping time for every later call.
* [Moving](../Accuracy/Lower/Sharp/Moving.lean) proves that the
  contraction with both branches tilted vanishes identically. It
  differentiates the real and imaginary axes separately. The terms
  from the moving bra cancel. The constant-bra polarization gives
  the same identity in [Velocity](../Accuracy/Lower/Sharp/Velocity.lean).
  The [vector Cauchy bound](../Accuracy/Lower/Sharp/Cauchy.lean)
  tests against the derivative itself. [Residual](../Accuracy/Lower/Sharp/Residual.lean)
  includes the derivative decomposition and its squared error summed
  over all visible coordinates. [Projected](../Accuracy/Lower/Sharp/Projected.lean)
  moves the two marks to the bra in the right coordinate, estimates
  the wrong coordinates and recovers the desired private overlap.
  The final comparison retains the coefficient $2MN\varepsilon$ and
  allows an absolute constant in the first-order error, as in line 87.

### Independent estimate with a fixed bra

* The entry selected by [sample](../Accuracy/Lower/Mixed.lean) is
  $(0,1),(0,0)$ on both input and output. The input is a matrix
  unit. [complete_entry](../QuantumSwitch/Channels/Entry.lean) obtains
  the bound from physical states. This proof allows $8\varepsilon$
  on the qubit and a factor $e^2+1$ per application of
  [Bernstein's inequality](../Accuracy/Lower/Bernstein.lean). These
  constants differ from line 34. The bound proved for the mixed
  coefficient has the same $MN\varepsilon$ dependence.
  [mixed_response](../Accuracy/Lower/Response.lean) uses both diameters
  of each parameter, which isolates the desired pair of insertions.
  The [sum over ordered marks](../Accuracy/Lower/Mixed.lean) is exact.
  In particular there is no error from first replacing the purified
  state by an approximation before differentiating it.
* The [purification](../Accuracy/Lower/Plan.lean) keeps the instrument
  outcomes. Its recursion for two marks splits by the actual next
  query on a history. In the [stopped bound](../Accuracy/Lower/Stopped.lean)
  the branch recursion sums the three propagated amplitudes with
  the same Kraus index. The gain is at most $e^3$ on
  $|z|=1/\sqrt m$. This yields a squared bound of order $mn$ for each
  mark orientation, also when histories have different temporal orders.
* The calculation at lines 67–85 is implemented by a polarized identity.
  [trace_twice](../Accuracy/Lower/Normalization.lean) uses an unperturbed
  bra and the unnormalized tilted ket. Their unmarked contraction
  preserves trace, and the final dephasing mark has zero contraction.
  [move_marked and circle_response](../Accuracy/Lower/Ordered.lean)
  move the two marks to the fixed bra and use the visible residual
  bound on the circle. The remaining scalar function is holomorphic
  and its value at zero is bounded by its boundary supremum.
  This avoids differentiating an error term that is known only in norm.

[The conclusion](../Accuracy/Lower/QubitBound.lean) combines both
orders, uses the omission test before dividing by any query count and
uses the [qubit restriction](../Paper/Exact/Dimension.lean) without
increasing the counts. The positive absolute lower bound on
$MN(M+N)\varepsilon$ is unconditional for the stated dimensions and
error range. The Lean statement includes $\varepsilon=0$ as well.

## A.S5.2 — output frames

I compared the two uses of differentiation, the physical order and the
same-call contribution in `frame.tex`, lines 24–736.

**Timing and choice of channels.**
[protocol_lower](../Accuracy/Lower/Frame/ProtocolBound.lean) first
restricts to a register of size $6k$, keeping $M,N$. The
[scheduling theorem](../QuantumSwitch/Circuits/Schedule.lean) then
constructs one comb for all fillings. Its length
$n=2\max(M+N,k^2)$ counts the two physical labels separately.
The channel witness in `AlternatingSimulation` is determined by the
equality of its map with this comb on the named channels. It gives no
additional choices of memory operations depending on the sampled
frames. [SimulatesPair.accurate](../Accuracy/Lower/Frame/Guarantee.lean)
checks the two visible projections and their alignment, using the same
private coordinates after exchanging the labels.

**Two metric derivatives.**
The [law](../Accuracy/Lower/Frame/Law.lean) has two independent copies
in the weighted integral. Its active index $p$ is shared in the sum
$S_A(i,p) S_B(j,p)$. This is a transpose on the second factor.
[GaussianLaw](../Accuracy/Lower/Frame/GaussianLaw.lean) supplies the
entire law including the sample support, the horizontal identity,
projection trace and moment bounds. The padded matrix has $h^2$ active
rows and $k^2$ columns. The [score](../Accuracy/Lower/Frame/GaussianScore.lean)
is multiplied by the cutoff, so it vanishes outside the region and
requires no quotient at a zero of the cutoff. The derivative of the
projection and the cancellation of the Gaussian term are both present.
[The comparison](../Accuracy/Lower/Frame/Aggregate.lean) retains
the two masses, each at least $1/2$, and allows $4\varepsilon$ in the
cross test of line 166. Consequently its absolute error is
$16Kk^2\varepsilon$. The ideal value is
$h^2(k^2-h^2)^2/k^6$, exactly the product of the three normalized
Bell pairings in lines 186–192.

**Reverse temporal orders.**
[Motion.causal](../Accuracy/Lower/Frame/Direction.lean) first evaluates
the inner product on the full purified output. The zero contraction of
a transfer and the zero contraction of a horizontal displacement are
different hypotheses. The former is used at the later transfer when
$u<t$, and the latter at the derivative when $u>t$. The slots of the
two labels are disjoint, which excludes $u=t$ and allows $u=s$.
[The Haar identity](../Accuracy/Lower/Frame/IbpEntry.lean) differentiates
both sides of the projected pairing. The adjoint term exchanges the
colors and transposes the matrix-unit indices. No bound on a derivative
of the residual state is assumed.

The [directional estimate](../Accuracy/Lower/Frame/Direction.lean)
keeps all four cases of the product rule. In particular, the
[same-call contraction](../Accuracy/Lower/Frame/DoublePair.lean) can be
nonzero. [DyadicClose](../Accuracy/Lower/Frame/DyadicClose.lean) controls
it using common left intervals and separated final calls. Here `weight`
is squared norm, so $512^2 n^3/k^4$ gives the required
$O(n^{3/2}/k^2)$ norm bound. The
[two control estimates](../Accuracy/Lower/Frame/HaarUpper.lean)
apply the two orientations separately and then use alignment.
The resulting [frame_bound](../Accuracy/Lower/Frame/Result.lean)
quantifies over all deterministic simulators with $d\ge 2$ and
$0<\varepsilon\le 1/4$, with a dimension-independent constant.
The auxiliary sampling law, alternating schedule and fixed-error bound
are all discharged in this conclusion.

## A.S5.3 — conditioning and the reverse-order test

I checked the chronology of each use of the two flipped bits in
`conditional.tex`, lines 30–860.

1. [The physical registers](../Accuracy/Lower/Rare/History.lean) include
   all four enabled subsets, both visible bits and the data. The
   trajectory retains every private emission and the comb environment.
   The clean and replacement alternatives in a query have orthogonal
   records. A disabled input and the inactive part of an enabled input
   use the same record, with the latter amplitude multiplied by
   $a=\sqrt{1-p}$. This shared record is essential to the comparison of
   sectors on tagged superpositions.
2. [Close.causal](../Accuracy/Lower/Rare/Causal.lean) applies one fixed
   test to the four input sectors. Its full-output premise sums over
   every visible address. The exact inclusion–exclusion coefficients
   are $1,-a^2,-a^2,a^4$. The resulting bound on the unnormalized
   selected vector is $136\sqrt{\varepsilon}$, with no dependence on the
   number of possible marked positions. There is no division by $p^2$
   and no causality premise on a postselected circuit.
3. [The centered energy](../Accuracy/Lower/Past/Balanced.lean) uses a
   prefix through the chosen replacement. Its zero partial trace is on
   the new $Y$ coordinate. The sum includes all suffixes and all output
   addresses. [centered_full and total_charge](../Accuracy/Lower/Past/Causality.lean)
   first sum these equalities and only then invoke `Close.causal`.
   In [first_time](../Accuracy/Lower/Past/Initial.lean) the auxiliary
   observer checks that the opposing list **so far** has at most $m$
   entries. That check is available when the replacement happens.
   The first-hit telescope controls the other list without truncating
   it. All retained patterns pass this prefix check. Enlarging the
   nonnegative bound to the unrestricted observer therefore gives the
   comparison at lines 683–780 without consulting future flags.
4. [The repeated-hit estimate](../Accuracy/Lower/Past/RepeatCost.lean)
   separately charges the two replacement-list tails. Both are
   estimated on [the full trajectory](../Accuracy/Lower/Rare/PhysicalWindow.lean).
   The resulting [reverse bound](../Accuracy/Lower/Past/Reverse.lean)
   has leading terms $mp^2/k^2$ and $\sqrt\varepsilon$ and residual
   $n^2 2^{-k}$, where $n$ is the number of physical times. It holds for
   each control and each sample. It does not condition the marginal of
   a past record on the final list length.

I also traced the link from the mixed interference to these private
tests. The [two Haar controls](../QuantumSwitch/Haar/Controls.lean)
allow the two polynomial degrees to vary with the retained pattern.
[Extraction](../Accuracy/Lower/Rare/Extraction.lean) supplies the
homogeneity, degree bounds and pointwise sum of squared coefficients.
[The projection estimate](../QuantumSwitch/Haar/Projection.lean) covers
degree zero. The [shape audit](../Verification/ShapeProjection.lean)
checks the content denominator and vanishing off the branching graph,
as well as the finite-vector extension. The common input and output
labels remain explicit in the [Gram comparison](../Accuracy/Lower/Rare/Compare.lean).
[Substitution](../Accuracy/Lower/Rare/Substitution.lean) changes both
clean records to replacements. [PatternLoss](../Accuracy/Lower/Rare/PatternLoss.lean)
charges the discarded weight on these changed histories with squared
factor $((1-\eta)/\eta)^2$. This is where the flag correspondence matters.

[integrated](../Accuracy/Lower/Rare/Balance.lean) needs a
samplewise reverse estimate. [Budget](../Accuracy/Lower/Rare/Budget.lean)
supplies it via `Past.reverse` for both controls. The count cutoff
$m=\lceil32\gamma k^2\rceil$ uses $n=2q_0$, giving $16np\le m$.
The [final dimension argument](../Accuracy/Lower/Rare/Quartic.lean)
uses the cubic estimate outside the intermediate range. The resulting
[rare_bound](../Accuracy/Lower/Rare/Result.lean) has the claimed uniform
$d^2\varepsilon^{-1/4}$ scale on the full range of the theorem.

## A.S5.4 — the known encoded family

The [audited proposition](../Verification/Encoded.lean) spells out all
parameters of `encoded_family`. It chooses positive constants from
$\alpha$ before the dimension, probability, isometry and reset state.
The circuit is then chosen before the two arbitrary active channels.
The dimension $k$ is positive, and the probability type imposes the
upper endpoint $p\le 1$. These are the quantifiers of
`conditional.tex`, lines 870–881. The resulting upper bound concerns a
promised family with **known** activation probability. It is consistent
with the universal lower bound in A.S5.3.

* [fromKraus_eq](../Accuracy/Lower/Encoded/Oracle.lean) checks
  independence of the active purification. The
  [reset identity](../Accuracy/Lower/Encoded/Reset.lean) is a statement
  about arbitrary matrices. Outside the code only diagonal control
  blocks survive. The [lift](../Accuracy/Lower/Encoded/Lift.lean)
  handles that outcome at the prescribed counts.
* [Tap.outcome](../Accuracy/Lower/Encoded/TapInstrument.lean) and
  [exact_split](../Accuracy/Lower/Encoded/Split.lean) check the
  coherent attenuation of off-diagonal as well as diagonal sectors.
  The two [program collections](../Accuracy/Lower/Encoded/TwoBanks.lean)
  precede the [two live calls](../Accuracy/Lower/Encoded/LivePrograms.lean).
  In particular the successful preparation is compared with a product
  of Choi states independently of the live input. The number of calls
  is $\lceil 2\lceil\alpha k^2\rceil/p\rceil+1$ per label.
* [decoder](../Accuracy/Lower/Encoded/Program/Decoder.lean) chooses the
  readout before $A,B$. A factorization of the program state is used in
  [decoder_bound](../Accuracy/Lower/Encoded/Program/DecoderBound.lean)
  to estimate the error. The readout has access only to the live and
  visible program registers. The comparison charges the second-order
  Kraus error and the cutoff tail. Since
  $\tau=p^2/(1-2p+2p^2)\le 2p^2$, the second-order term is $O(p^4)$.
  [code_uniform](../Accuracy/Lower/Encoded/Uniform.lean) uses this
  estimate below an $\alpha$-dependent threshold and the unit bound on
  trace distance above it, including $p=1$.
* [known_budget](../Accuracy/Lower/Encoded/KnownBudget.lean) makes the
  extra assumption $bq_0\le q$ explicit in the final budget
  comparison. This is the positive lower ratio required at lines
  1039–1048. It is absent from the construction itself.

## Review result

I found no change to the four top-level mathematical statements and no
missing causal or sampling hypothesis in their Lean applications.
Several numerical constants and intermediate representations differ
from the displayed derivations. The unchanged conclusions use absolute
constants or, for the promised-family upper bound, constants depending
only on $\alpha$.
