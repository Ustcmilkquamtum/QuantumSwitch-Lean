# Review of Supplement S3.D and the square Wishart estimate

The source is `s4-approximate-simulation.tex`, lines 459–2004. I
checked the dimensional factors and the order of the limiting arguments
in that proof. I also supplied a second Lean route through the single
sphere net, with the original logarithmic moment. I contributed to the
deterministic circuit, opening, and aggregation modules discussed
below. Their review here checks correspondence to the source.

## S3.5 and the logarithmic moment

For independent unnormalized Gaussian blocks, the three free system
index counts in the Wick sum are the cycle counts of $\sigma$,
$\tau$ and $\sigma^{-1}\tau$. The two free Kraus counts are those
of $\gamma\sigma$ and $\gamma\tau$. Inserting an omitted position
subdivides the two shifted cycles while introducing a fixed point for
each unshifted permutation. This preserves the normalized weight,
including the all-omitted case. The centered sum therefore has no
common fixed points. Each surviving position moves under at least two
of the three unshifted permutations. Their lengths sum to at least
$p$, which is the source of the $(r/d)^p$ factor. The two Wishart
sums can be separated after this extraction, without assuming that
the Kraus products themselves are independent.

The general Wick and polar identities used in both routes are checked
by [Verification.Gram](../Verification/Gram.lean) and
[Verification.Polar](../Verification/Polar.lean).
The original implementation uses two sphere nets, exponent $2r$, and
a constant 648. [Verification.LogGram](../Verification/LogGram.lean)
checks a separate derivation of the sharper estimates in lines 704–731.

| Step | Declaration in `QuantumSwitch.Gaussian` |
| --- | --- |
| Single radius-$1/2$ input net, cardinality $5^{2r}$, fixed-vector exponential moment $2^r$ | [LogNet](../QuantumSwitch/Gaussian/LogNet.lean), `half_net`, `row_exponential`, `single_net_mgf` |
| $\Pr(\|Z^*Z/r\|>t)\le5^{2r}2^re^{-rt/8}\le e^{-rt/16}$ for $t\ge64$ | [LogTail](../QuantumSwitch/Gaussian/LogTail.lean), `single_net_tail_raw`, `single_net_tail` |
| $\mathbb E\operatorname{Tr}[(Z^*Z/r)^p]\le r(64^p+p!(16/r)^p)\le r\,80^p$ for $1\le p\le r$ | [LogMoment](../QuantumSwitch/Gaussian/LogMoment.lean), `covariance_factorial`, `single_net_moment` |
| Logarithmic exponent and $r^2\le e^p$ | [LogChoice](../QuantumSwitch/Gaussian/LogChoice.lean), `logHalf_eq`, `logHalf_large`, `log_power_cost`, `log_loop_bound` |
| Centered expectation after dividing by $d^3$, bounded by $80^2 e\,r/d$ | [LogProduct](../QuantumSwitch/Gaussian/LogProduct.lean), `log_centered_normalized` |
| Polar factor and both orders | [LogGram](../QuantumSwitch/Gaussian/LogGram.lean), `log_gram_polar`, `log_gram_bound` |

The exponential moment also gives the factorial estimate directly.
For $u=\|Z^*Z/r\|\ge64$,
$u^p\le p!(16/r)^p e^{ru/16}\le p!(16/r)^p e^{-4r}e^{ru/8}$.
The expectation of the last exponential is at most $50^r\le e^{4r}$.
This replaces the integral of the tail with the same final factorial
bound. The degree $2\lceil\log r\rceil$ lies in $[1,r]$ once $r\ge4$.
This is sufficient in the paper, where $r=\lfloor\delta d\rfloor$
for fixed $\delta>0$ and sufficiently large $d$. The Lean proof also
covers $r=2$ and $r=3$. For the latter $4!\le3^4$ suffices. At $r=1$
it takes $p=2$ and applies the factorial estimate directly. The
two-order result in `log_gram_bound` consequently holds for all
$1\le r\le d$, with $C=16(80^2 e+2)$.

## S3.4 and the remaining estimates

* Lines 459–575. The dephasing construction has worst-case error
  exactly $1/2$ on the two identity channels, verified in
  [Verification.Threshold](../Verification/Threshold.lean).
  In the interference experiment the input-first convention puts the
  same two Kraus labels into both branches. The observable is scaled
  by $r^2/d$ on its off-diagonal block. The trace of each corresponding
  Gram matrix is $r^2$. The averaged lower signal in
  [Haar.Purity](../QuantumSwitch/Haar/Purity.lean) uses the
  nonnegative Hilbert–Schmidt square together with an exact second
  moment. This gives $1-2(r/d)^2$ for the noiseless averaged signal.
* Lines 733–978. The padded schedule has one slot of each label per
  round. Fixing all outcomes before calculating the probabilities
  would introduce nonlinear normalizations. The Lean histories keep
  unnormalized amplitudes, so each active variable occurs exactly
  once per designated slot. Two fresh pairs and three Bell bras give
  $d^{-5/2}$, and the two normalized private insertions supply $1/r$.
  Both orders use the same vacancies and the same label order.
* Lines 979–1376. The lost degree component is controlled by the
  ambient gap $dr-d$, which is positive throughout the large-rank
  regime. [Verification.Haar](../Verification/Haar.lean) checks the
  contraction estimate including degree zero. Its proof uses the
  energy decomposition of the conjugate contraction and positivity
  of a replacement operator. The source uses a dual Pieri dimension
  ratio at this point. The [dual proof](ReviewDual.md) gives this calculation
  separately, including the branch selection and the permutation Gram matrix.
  The content correction to the adjoint of
  multiplication and the finite frequency estimate retain
  interference between different input shapes. The input orbit
  bound applies to the phased amplitudes and to arbitrary spectators.
  [Verification.HaarPatterns](../Verification/HaarPatterns.lean)
  includes the two-order estimate on physical histories.
* Lines 1377–1651. The input-side Gram matrix includes zero
  eigenvalues. The lower inequality is therefore useful only after
  the column cutoff as well as the row cutoff. The swap amplitude is
  $1/\ell$, with one-box contents between $-\nu'_1$ and $\nu_1$.
  The output-side inequality uses $\lambda_1-1$.
  [Verification.Bell](../Verification/Bell.lean) checks the two
  sector bounds. [Verification.Environment](../Verification/Environment.lean)
  places the exceptional set before the choice of circuit. The
  proofs use the squared norm bounds on individual row selections
  and on the full exterior creation operator. The latter acts on
  a space of dimension $2^r$. The first implementation absorbs
  this factor with a moment of order $2d$.
  [Verification.LogColumn](../Verification/LogColumn.lean) checks
  the source's choice $h=d$ directly. The normalized column uses
  $1/\sqrt{dr}$ times the unscaled Gaussian blocks.
  [LogColumnMoment](../QuantumSwitch/Gaussian/LogColumnMoment.lean)
  leaves one free block label per Wick pair and cancels the resulting
  $r^h$ factor. [LogColumnTail](../QuantumSwitch/Gaussian/LogColumnTail.lean)
  applies trace domination for every positive degree, including odd
  $d$. [Degree](../Paper/Lower/Environment/Degree.lean) specializes
  to the finite subset basis. It gives the bound
  $2^r d\,80^d$ for the moment and $d(160/t^2)^d$ for the probability
  of exceeding $t>0$ when $1\le r\le d$. Choosing $t=36$ in the
  [polar transfer](../QuantumSwitch/Gaussian/LogColumn.lean) gives
  squared norm at most $5184$ with failure probability at most
  $3e^{-d}$ for $1000\le r\le d$. The joint bound for both tests
  is $6e^{-d}$ with the same norm constant.
* Lines 1653–1912. The window projection acts on the untouched
  occupied environments. Its complement is bounded on the state
  before applying the three Bell bras. In the reverse-order
  estimate the reference tests do not commute with one another.
  Chronological first success gives the telescoping mass bound.
  The fresh half is independent of the stored earlier input at
  that cut. The last target projection is retained in the repeated
  part, enabling the second collective estimate.
  [Verification.Reverse](../Verification/Reverse.lean) permits
  either list to contain up to $d^2$ marked slots. This includes
  the paper's restriction on total length.
* Lines 1914–2004. Replacing an active pair and reweighting by
  $(1-\eta)^2/\eta^2$ gives an expected reversed contribution
  proportional to $(1-\eta)^2 q/(\eta d^2)$. The factor $\eta$
  gained here comes from the expected number of replacements in
  the two lists. The proof in [Estimate](../Paper/Lower/Estimate/ScalarForm.lean)
  uses a positive Young-inequality parameter to absorb the cross
  terms. It takes the rank proportional to $td$ and the cutoff
  proportional to $t^2d$ at each fixed $t>0$. This controls the
  tails for any subquadratic budget and permits the dimension limit
  first, then $t\downarrow0$. It reaches the same threshold without
  requiring the intermediate display with an $O(\delta^2)$ remainder
  for every separate choice of the parameters. A second proof retains
  that intermediate bound with the parameters independent. See the
  [fixed-fraction review](ReviewPaperLower.md) and
  [Verification.PaperSharp](../Verification/PaperSharp.lean).
  [Verification.Quadratic](../Verification/Quadratic.lean) and
  [Verification.Approximate](../Verification/Approximate.lean)
  check the lower bound and the qubit and all-dimension consequences.

I found no change needed to the original sufficiently-large-dimension
statement. The cutoff choices and the alternative proofs above are
relevant to matching the intermediate steps.
