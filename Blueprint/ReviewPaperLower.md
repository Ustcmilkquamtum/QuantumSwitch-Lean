# P.S3.4 and the fixed-rank-fraction limit

I checked the query lower bound in `s4-approximate-simulation.tex`,
lines 459–1978 of the [pinned supplement](sources.json). Both Lean
derivations give the advertised quantifiers. For **each fixed**
$0<\varepsilon<1/2$, there are $c_\varepsilon>0$ and $d_0$ such that
**every** feasible allocation in dimension $d\ge d_0$ has
$M+N\ge c_\varepsilon d^2$. The constant and the dimension threshold may
depend on the error. The bound is uniform in the circuit, its memory and
its allocation.

I found one difference in the intermediate estimates. The first
derivation, [Verification.Quadratic](../Verification/Quadratic.lean),
ties three parameters together and leaves an error of order $t$ in the
dimension limit. This suffices for the lower bound. The supplement also
gives a stronger statement at each fixed pair $(\delta,\eta)$. The
second derivation, [Verification.PaperSharp](../Verification/PaperSharp.lean),
retains that statement, including the $O(\delta^2)$ error, separately
vanishing differentiated interference and the lower and upper limits
of the physical statistic. I found no need to change the manuscript's
theorem or its hypotheses.

This review concerns correspondence with the source and the assembly of
P.S3.5–9. [ReviewGram](ReviewGram.md) discusses the auxiliary moment
estimates in more detail. I wrote the second derivation and contributed
to the schedule, Haar calculus and purity calculation. Those portions
are checks of my own work. The two derivations share the finite circuit
and mathematical libraries.

## What is measured

* **Lines 459–487.** The dephasing benchmark is checked separately in
  [Threshold](../Verification/Threshold.lean). The lower bound concerns
  a single [switch circuit](../QuantumSwitch/QueryComplexity/Switch.lean)
  chosen before the input channels. Its guarantee includes every
  reference through [CompleteBound](../QuantumSwitch/Channels/CompleteBound.lean).
  The cost counts each physical query once. The later padding to $2q$
  positions is internal to the proof.
* **Lines 497–575.** The [probe](../Paper/Lower/Flags/Probe.lean)
  has amplitude $1/\sqrt{2d}$ when the reference and target indices
  agree. The [two orders](../QuantumSwitch/Haar/Orders.lean) both
  index the columns by $(i,j)$, with products $B_jA_i$ and $A_iB_j$
  and scale $r/\sqrt d$. The second order permutes the label pair back
  after exchanging the channels. Consequently the 01 block of the
  [observable](../Paper/Lower/Flags/Observable.lean) has scale $r^2/d$.
  [Ideal](../Paper/Lower/Flags/Ideal.lean) gives
  $\operatorname{Re}\operatorname{Tr}(G_0G_1)/r^2$ for its clean
  expectation. The norm bound uses half the sum of the two squared
  operator norms of the scaled column matrices.
* **P.S3.5, lines 576–731.** The [Gram estimate](../QuantumSwitch/Haar/Gram.lean)
  bounds the expectation of either squared norm by
  $A=1+G(r/d+1/r)$, where $G$ is `Haar.gramConstant`. For the clean
  expectation the code also uses [Haar.gram_cross](../QuantumSwitch/Haar/Purity.lean),
  derived from a [two-copy moment](../QuantumSwitch/Haar/SwapMoments.lean).
  It gives the lower bound $1-2(r/d)^2$. This strengthens the averaged
  clean lower estimate needed here. The two inputs are independent Haar
  draws, each reused at every occurrence of its label. There is no
  independence assumption on the $r^2$ products.
* **Lines 733–770.** The bound on a [reference observable](../Paper/Lower/Flags/Reference.lean)
  costs $2\varepsilon$ times its norm, since the metric has a factor
  $1/2$. Each query has [depolarizing weight](../Paper/Lower/Flags/Noise.lean)
  $\eta$. In the ideal switch the two clean inputs have weight
  $(1-\eta)^2$. [Flags.lower](../Paper/Lower/Flags/Signal.lean) and
  [Sharp.signal_lower](../Paper/Lower/Sharp/Signal.lean) give the
  following lower bound for the mean signal $S$.

$$
 S\ \ge\ (1-\eta)^2(1-2(r/d)^2)
       -[1-(1-\eta)^2+2\varepsilon]A .
$$

The observable may depend on the sampled isometries because the
guarantee holds for each channel pair. The circuit has no access to
those isometries or to the replacement flags.

## A common schedule and the two polynomials

Lines 771–833 use the classical choice of the next label. The inductive
[schedule construction](../QuantumSwitch/Circuits/Schedule.lean)
selects one alternating comb for **all** channel pairs. The unused
slot of a round acts on a dummy system and the operation on that
system is trace preserving. The [branch merge](../QuantumSwitch/Circuits/CombMerge.lean)
keeps different outcomes in orthogonal records. Hence both controls
use a common [plan](../Paper/Lower/Estimate/Plan.lean) and changing the
noise level does not change the comb.

The [mask expansion](../Paper/Lower/Flags/Ensemble.lean) sums over
independent hidden Bernoulli flags. In a fixed pattern the amplitude
uses one entry for every active slot, including dummy queries. Its
[polynomial](../Paper/Lower/Pattern/Polynomial.lean) has bidegree
$(m_A,m_B)$ and is unnormalized on each branch. Summing squared
amplitudes over the private records gives the required
[uniform bound](../Paper/Lower/Flags/Normalization.lean).
[Flags.observed](../Paper/Lower/Flags/Circuit.lean) identifies this
expansion with the circuit output on the probe. In particular,
[Sharp.FromCircuit.integral](../Paper/Lower/Sharp/Observation.lean)
identifies the sequence used for the limiting argument with an
integrable expectation of the original `c.output`, with no marked
channels made available to the simulator.

For lines 834–939, [Pattern.mixed_amp](../Paper/Lower/Pattern/Mixed.lean)
differentiates before evaluation on isometries. Each ordered choice
of an active A position and an active B position occurs once. There
is no division by $m_A m_B$. The selected slots each prepare a
normalized pair. The [three bras](../Paper/Lower/Pattern/Pair.lean)
supply $d^{-3/2}$, so both preparations and the bras together give
$d^{-5/2}$. The two label insertions give $1/r$. This agrees with
$r/(\sqrt d\,(dr)^2)$ in the derivative formula.
[Pattern.insert0 and insert1](../Paper/Lower/Pattern/Insert.lean)
reverse the system connections while retaining the same label order.
[Collect](../Paper/Lower/Pattern/Collect.lean) sums coherently over the
vacancies. If one active list is empty, the differentiated amplitudes
are zero.

## Why the fixed-fraction error is quadratic

Lines 940–1376 use the input orbits, P.S3.6 and the projection onto the
two lowered degrees. Write $D=dr$,
$\lambda=(2q)/D+q^2/D^2$, $\kappa=\mathrm{bernC}^2\lambda$ and
$B=2560024$. Here $B$ comes from the [orbit estimates](../QuantumSwitch/Gaussian/MeanCap.lean).
The bound with the two actual counts $m_A,m_B$ is checked by
[HaarPatterns](../Verification/HaarPatterns.lean). For the uniform
estimate in the limit one may bound both counts by $q$.

[Sharp.projection_orders](../Paper/Lower/Sharp/Projection.lean)
constructs the projection witnesses for both controls. If a degree
would be negative the corresponding polynomial is zero. The witnesses
are orthogonal to the residual against every polynomial test. The
following are squared Haar norms, including the normalization
$r/\sqrt d$.

$$
 \|(1-P)v_s\|_2^2\le 2(B+1)(r/d)^2,\qquad
 \|Pv_s-w_s\|_2^2\le \kappa^2 B .
$$

The [one-variable projection](../QuantumSwitch/Haar/Projection.lean)
uses a gap of $dr-d$ via the energy of the conjugate contraction. The
manuscript obtains this estimate with a dimension ratio. The
[phased orbit estimate](../QuantumSwitch/Haar/OrbitBound.lean) bounds
the whole sum of amplitudes. The
[content correction](../QuantumSwitch/Haar/Coherent.lean) retains
products between different shapes. The hypotheses used by the code
hold for $1000\le r\le d$. The manuscript's extra conditions
$m_A,m_B<dr$ also hold eventually under the stated subquadratic
budget at fixed $\delta>0$.

For Eq. (quad-mean), let $U$ be twice the real part of the mean
overlap of the two differentiated vectors, and put
$E=H((r/d)^2+\lambda^2)$ with $H=$ `Haar.errorConst 2560024`.
Each order has mean squared defect at most $E$ by
[Controls](../QuantumSwitch/Haar/Controls.lean). Expanding $v_s$ as
$w_s+(v_s-w_s)$ produces a product of two defects and two mixed
products. The first contribution is at most $2E$. Each mixed product
pairs a defect with the other lowered polynomial. The
[weak projection bound](../Paper/Lower/Sharp/Weak.lean) removes the
orthogonal part of that pairing. It is essential here that both
controls have the same active degrees. The
[signed tests](../Paper/Lower/Sharp/Signed.lean) cover both signs.
The sum of the two differentiated energies is bounded by $4(A+E)$.
Integrating gives the explicit two-sided estimate
[Sharp.quad_mean](../Paper/Lower/Sharp/Interference.lean).

$$
 |S-U|\le 4\kappa(A+E)+2E+2\kappa B .
$$

At fixed $\delta>0$, $q=o(d^2)$ implies $\lambda,\kappa\to0$ and
$E\to H\delta^2$. Applying Cauchy–Schwarz just once to the total
defect would lose this power of $\delta$.

## Vacancies, Young windows and causality

* **P.S3.7, lines 1377–1510.** The [Bell spectrum](../Verification/Bell.lean)
  includes the kernel on the direct sum before insertion. The
  [two-list Gram bound](../Paper/Lower/Coherent/Deviation.lean) has
  deviation $2j/r+(j/r)^2$ on the kept window. Its lower bound there
  is $1/4$ once $j/r\le 1/2$. The
  [mass and different-pair inequalities](../Paper/Lower/Coherent/Projection.lean)
  recover the total mass of the individual pairs from the coherent
  mass and the discarded mass. The global upper bound
  $(1+q/r)^2$ is used only with the tail penalty.
* **P.S3.8, lines 1511–1652.** The
  [exceptional set](../Paper/Lower/Environment/Random.lean) is chosen
  before the circuit, pattern or vacancies. At $C=65536$ its
  probability for each channel is at most $Ce^{-d}$. On the
  complement the [row](../Paper/Lower/Environment/Row.lean) and
  [column](../Paper/Lower/Environment/Column.lean) estimates use
  the actual chronological lists of untouched environments. The
  [window loss](../Paper/Lower/Environment/Window.lean) is applied
  before contraction. [Paired loss](../Paper/Lower/Pattern/Loss.lean)
  then passes through the Bell bras, which act on other registers.
* **Lines 1653–1715.** The manuscript keeps lengths $< k$. Lean keeps
  lengths $\le j$ with [the choice](../Paper/Lower/Sharp/Window.lean)
  $j=\lceil64(C+1)(\sqrt q+q/r)+\log^2d\rceil-1$ in the large
  dimension regime. The code uses
  $T_j=2^{-j}+2Ce^{-d}$, allowing for both tails and the two draws.
  [Sharp.tail_zero](../Paper/Lower/Sharp/Tail.lean) gives
  $(1+q/r)^2q^2T_j\to0$. This step permits $q/r$ to diverge.
  The parameter $j/r\to0$ at each fixed $\delta>0$.
* **P.S3.9, lines 1716–1913.** The
  [first-success decomposition](../Paper/Lower/Reverse/First.lean)
  keeps the reference tests in chronological order. The
  [fresh-half calculation](../Paper/Lower/Reverse/Fresh.lean)
  uses independence at the cut on a previously unsuccessful branch.
  The repeated part keeps the last target test and uses the
  [transfer identity](../Paper/Lower/Reverse/Transfer.lean).
  The [product marginal](../Paper/Lower/Reverse/Marginal.lean)
  holds before conditioning. Its [tail bound](../Paper/Lower/Reverse/Residual.lean)
  passes to the sum of first-success branches by commutation and
  telescoping. A cutoff at length $32d$ and a discarded weight at
  most $d^{-4}$ suffice for the
  [two collective estimates](../Paper/Lower/Reverse/Double.lean).
  [Reverse.reverse](../Paper/Lower/Reverse/Theorem.lean) gives
  $9000(|I_A|+|I_B|)/d^2$ whenever each list has length at most
  $d^2$. This includes the supplement's total-slot condition.
* **Lines 1914–1961.** [Flags.reweight](../Paper/Lower/Flags/Marked.lean)
  is an exact identity before dividing by $\eta^2$. The
  [mean number of replacements](../Paper/Lower/Flags/Probability.lean)
  is $2q\eta$. Thus [each reversed order](../Paper/Lower/Flags/Average.lean)
  costs at most $R_\eta=18000(1-\eta)^2q/(\eta d^2)$. The expectation
  is over the flags, with the two sampled channels held fixed.

The [equal-pair estimate](../Paper/Lower/Coherent/Diagonal.lean)
uses Young's inequality with any $0<\tau\le1$. It is applied after
separating the two temporal ranges. Together with the
[fixed-pattern estimate](../Paper/Lower/Pattern/Fixed.lean) this gives
[Sharp.temporal_bound](../Paper/Lower/Sharp/Temporal.lean).

$$
 |U|\le64(j/r+\tau)(A+E)+32\tau^{-1}R_\eta
       +32(1+q/r)^2q^2T_j .
$$

## Limits and the lower-bound quantifiers

Lines 1962–1978 take the dimension limit first.
[Sharp.physical_interference](../Paper/Lower/Sharp/Asymptotic.lean)
requires only $d_n\to\infty$ and $q_n/d_n^2\to0$ for a sequence of
arbitrary circuits. The [joint witness](../Paper/Lower/Sharp/Joint.lean)
uses the same plan for $S$ and $U$ for every noise level at a given
dimension and rank. At $r_n=\lfloor\delta d_n\rfloor$ the proof fixes
$\delta,\eta>0$, takes $n\to\infty$ for a fixed positive $\tau$, then
lets $\tau\downarrow0$. Consequently $U_n\to0$ and
$\limsup|S_n-U_n|,\limsup|S_n|\le 2H\delta^2$. The vanishing of $U_n$
requires no approximation guarantee. There is no uniform convergence
claim as $\eta\downarrow0$ or $\delta\downarrow0$.

[Sharp.physical_limits](../Paper/Lower/Sharp/Result.lean) applies
the simulation guarantee to the measured signal. For the same
dimension and budget limits, every fixed $0\le\varepsilon\le1$ and
every fixed $0<\delta,\eta\le1$, it proves

$$
 1-2\varepsilon-4\eta-(2+3G)\delta
 \ \le\ \liminf S_n\ \le\ \limsup S_n\ \le\ 2H\delta^2 .
$$

The proof through [Sandwich](../Paper/Lower/Sharp/Sandwich.lean)
combines the one-sided estimates directly. It establishes boundedness
of the statistic before using the order of the lower and upper limits.
Only finitely many terms can have $q_n>d_n^2$. Clipping the budget in a
comparison sequence leaves every physical statistic unchanged. The
constants $G,H$ are independent of $\eta,\delta,\varepsilon$. Taking
$\eta\downarrow0$ and then $\delta\downarrow0$ forces
$\varepsilon\ge1/2$.

If no uniform positive lower constant existed, one could select
$d_n\ge n+1$ and a feasible budget below $d_n^2/(n+1)$ for each
$n$. `Sharp.uniform` makes this choice at the level of the finite
inequalities. `Sharp.quadratic` supplies those inequalities for
every circuit. `Sharp.quadratic_cost` passes to the
[minimum cost](../QuantumSwitch/QueryComplexity/Minimum.lean) with a
natural ceiling, including the case of an empty feasible set.

The [separate Haar review](ReviewDual.md) also checks the dual Pieri
and content formulas used in the single-isometry part of P.S3.6.

## Comparison with the first derivation

The original [finite scalar inequality](../Paper/Lower/Estimate/ScalarForm.lean)
bounds the whole pair of errors using a factor $\tau^{-1}$. It takes
$\delta=\eta=\tau=t$, $r=\lfloor td\rfloor$ and
$j=\lfloor tr\rfloor$, with $0<t\le1/2$. The
[width check](../Paper/Lower/Estimate/Parameters.lean) uses
$j/d\to t^2>0$. At fixed $t$, $j/r\to t$ and
$2\tau^{-1}E\to2Ht$. The
[limiting inequality](../Paper/Lower/Estimate/Limit.lean) thus has
right side $140t(1+Gt+Ht^2)+2Ht$. Its left side tends to
$1-2\varepsilon$ as $t\downarrow0$. This justifies the
[first obstruction](../Paper/Lower/Estimate/Obstruction.lean)
and its [quadratic conclusion](../Paper/Lower/Quadratic.lean).
Keeping the parameters independent and testing the mixed terms
against the lowered polynomials is what additionally recovers the
fixed-fraction intermediate bounds of the manuscript.
