# The smooth test law of A.S2.1

[Verification.ScoreDensity](../Verification/ScoreDensity.lean) checks the
construction from the [accuracy note](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/680d2b8a954161b2c81d67cceb33be5911af31be/docs/accuracy/accuracy-note.tex)
between `eq:scoreJ` and `eq:scoretarget`. The Lean namespace is
`QuantumSwitch.Accuracy.Score.Polar`. The physical differential `Wirtinger.J`
and its normalization are described in [ScoreDirections](ScoreDirections.md).

[Theorem](../Accuracy/Score/Polar/Theorem.lean) gives `score_parts`.
For every finite nonempty index type of size $k$, every $0<p\le1/4$,
and independently normalized flat volumes $\nu$ on complex matrices and
$\eta$ on Hermitian matrices, it constructs one probability law $\mu$ and
one traceless field $S$. For **every** globally $C^1$ matrix response $r$,
both sides are integrable and

$$
\int J(r)(K)\,d\mu(K)=\int\operatorname{Tr}[S(K)r(K)]\,d\mu(K),
\qquad \int\|S(K)\|_{\rm op}\,d\mu(K)\le 1824/p.
$$

The same $\mu$ enters both estimates in
[Compare](../Accuracy/Score/Polar/Compare.lean).

## Flat volume and the unitary conditional law

Write $G(K)=K^\dagger K$ and $j(A)=|\det A|^{2k}$.
[Determinant](../Accuracy/Score/Polar/Determinant.lean) proves that the
real Jacobians of $K\mapsto KA$, $K\mapsto AK$ and
$C\mapsto A^\dagger CA$ on the corresponding spaces all equal $j(A)$.
For the last calculation, write the full complex matrix space as two
real copies of the Hermitian space. Congruence acts identically on each
copy. Taking determinants gives the square of the desired absolute
determinant. [Singular](../Accuracy/Score/Polar/Singular.lean) also
checks the note's expression for the diagonal and off-diagonal factors,

$$
\prod_i s_i^2 \prod_{i<j}(s_i s_j)^2
=\left(\prod_i s_i^2\right)^k=j(A).
$$

The volume proof derives the density by integrating in two orders.
Let $\mathcal P$ denote the positive definite cone,
$B=\mathcal P\cap\{C:\|C-I\|_{\rm op}<1\}$ and
$f(C)=1_B(C)|\det C|^k$. For nonnegative measurable $h$ supported on
$\mathcal P$, [Balance](../Accuracy/Score/Polar/Balance.lean) evaluates

$$
\iint f(C) h(K^\dagger CK)\,d\nu(K)\,d\eta(C).
$$

* For $C=A^\dagger A\in B$, the substitution $K\mapsto AK$ cancels
  $|\det C|^k$. The result is $\eta(B)\int h(G(K))\,d\nu(K)$.
* For invertible $K$, substitute $D=K^\dagger C K$.
  The resulting factor $j(K)^{-1}f(K^{-\dagger}DK^{-1})$ has a
  constant integral in $K$ on $\mathcal P$. In
  [Kernel](../Accuracy/Score/Polar/Kernel.lean), `kernel_constant`
  uses $D=A^\dagger A$ and $K=XA$ to cancel $j(A)$.
  For singular $K$, $h(K^\dagger CK)$ vanishes.

Taking $h=1_B$ fixes the constant.
[Volume](../Accuracy/Score/Polar/Volume.lean) proves that both volumes in
$c=\nu(G^{-1}B)/\eta(B)$ are finite and positive. Its `flat_pushforward`
is the measure identity
$(G_*\nu)|_{\mathcal P}=c\,\eta|_{\mathcal P}$.
The density is therefore a positive constant on the open cone.
[Haar](../Accuracy/Score/Polar/Haar.lean) proves `flat_polar` for every
nonnegative measurable $F$ by left invariance of matrix volume and
right invariance of the normalized compact-group Haar law,

$$
\int_{K\ {\rm invertible}} F(K)\,d\nu(K)
=c\int_{\mathcal P}\int F(U\sqrt C)\,dU\,d\eta(C).
$$

This formulation suffices because the physical density has compact
support in the invertible set.

## The cutoff and the Gaussian

[Cutoff](../Accuracy/Score/Polar/Cutoff.lean) smooths
$\max(0,\min(1,13/4-8\|H\|_{\rm op}))$ by convolution with a normalized
smooth bump. The bump's operator radius $1/[32(k+1)]$ puts it inside a
Hilbert–Schmidt ball of radius $1/32$. The result $\xi$ is smooth,
8-Lipschitz, in $[0,1]$, and equal to one on $\|H\|_{\rm op}\le1/4$.
Its closed support lies in $\|H\|_{\rm op}\le7/16$.

[Quadratic](../Accuracy/Score/Polar/Quadratic.lean) splits a circular
complex Gaussian matrix $X$ into Hermitian real and imaginary parts.
After scaling both by $\sigma=1/(32\sqrt k)$ the quadratic energy
separates. Thus the first component $Y$ has density proportional to
$b(Y)=\exp(-1024k\operatorname{Tr}Y^2)$ with respect to $\eta$, as
proved in [Marginal](../Accuracy/Score/Polar/Marginal.lean).
[QuadraticTest](../Accuracy/Score/Polar/QuadraticTest.lean) identifies
the distribution of $v^\dagger Yv$ for every unit $v$ with that of
$\sigma\operatorname{Re}z$ for a standard circular Gaussian $z$.
It verifies zero mean and variance $(2\cdot1024k)^{-1}$.

[Net](../Accuracy/Score/Polar/Net.lean) approximates an extremal
eigenvector by a vector of a $1/4$-net. Its `note_tail` gives

$$
\Pr(\|Y\|_{\rm op}>1/4)\le 2\cdot9^{2k}e^{-1024k/64}\le1/2.
$$

The proof of `sharp_tail` even omits the factor $2$ by bounding the
absolute real part with the complex modulus. Thus the cutoff retains
at least half of the initial mass.

## The gradient and its transfer

[Gradient](../Accuracy/Score/Polar/Gradient.lean) represents the real
Hermitian differential by the unnormalized trace pairing. For
$M=\nabla\xi(H)$, the derivative in the direction $M$ gives
$\|M\|_{\rm op}^2\le\operatorname{Tr}(M^\dagger M)\le8\|M\|_{\rm op}$.
In particular the Hilbert–Schmidt norm is at most 8.
[Density](../Accuracy/Score/Polar/Density.lean) and
[Normalize](../Accuracy/Score/Polar/Normalize.lean) prove for
$g=a\xi b$ that

$$
\int g\,d\eta=1,\qquad
\nabla g=a b\,\nabla\xi-2\cdot1024k\,gH,\qquad
\int\|\nabla g\|_{\rm op}\,d\eta\le16+896k\le912k.
$$

The $16$ uses the retained probability. The $896k$ uses the support
radius $7/16$. [Coordinates](../Accuracy/Score/Polar/Coordinates.lean)
sets $E=I-G(K)$ and $H(K)=(E-3pI/2)/p$.
[Transfer](../Accuracy/Score/Polar/Transfer.lean) chooses a positive
constant $q$ for the flat volume in these affine coordinates.
The physical density $\phi(K)=q g(H(K))$ has
$17pI/16\le E\le31pI/16$ throughout its closed support.
The law $d\mu=\phi\,d\nu$ pushes forward under $H$ to $g\,d\eta$.

For $B_{ij}=e_{ij}-\delta_{ij}I/k$,
[Score](../Accuracy/Score/Polar/Score.lean) computes

$$
\partial_{(K^\dagger)^{-1}B_{ij}}\phi
=-\frac{q}{p}\operatorname{Tr}[(\nabla g)B_{ij}],\qquad
S(K)=\frac{(\nabla g)^T-I\operatorname{Tr}(\nabla g)/k}{kp\,g(H(K))}.
$$

At a zero of $g$ the gradient vanishes by the local minimum condition
and $S$ is zero. [ByParts](../Accuracy/Score/Polar/ByParts.lean)
integrates the two real coordinate derivatives directly on matrix
space. The lifting coefficients have zero Wirtinger derivative, and
the weighted fields vanish near singular matrices.
[Law](../Accuracy/Score/Polar/Law.lean) then proves the identity for
$\mu$, including both integrability claims. Centering costs a factor
of at most two in operator norm, giving $1824/p$.

## Application on the same probability space

[Target](../Accuracy/Score/Polar/Target.lean) removes scalar terms by
the zero trace of $S$, then tests the centered trace-norm error
$\delta$ without differentiating it. The ideal integral is exactly
$-w(1-k^{-2})$. [Stationary](../Accuracy/Score/Polar/Stationary.lean)
proves that $U^T K$ for independent Haar $U$ still has law $\mu$.
This permits averaging the physical integrand on each orbit.

[Pointwise](../Accuracy/Score/Polar/Pointwise.lean) gives `scorelow`
with the pointwise condition of the note. Write $h(K)=Fv_q(K)$ with
$v_q$ the column of degree-$q$ monomials, and let $P$ project onto the
spectral subspace $N_m\le\alpha$. For each admissible $K$, assume only
$P h(K)=h(K)$. The coefficients $PF$ have the same physical records as
$F$ on the test interval. Integration by parts against the fixed field
$S$ therefore gives the same integral of $J$ for both marginals,
even if the coefficient arrays differ. On $PF$, `orbit_low` uses the
Haar polynomial estimate. Stationarity and `mass_trace` yield exactly

$$
\operatorname{Re}\mathcal J(r_h)
\ge-\left(2\ell/k^2+\alpha/p\right)
\int\|\widehat h(K)\|^2\,d\mu(K).
$$

[Compare](../Accuracy/Score/Polar/Compare.lean) applies `scorelow`
to every surviving coefficient array. The coefficient projection
implies the pointwise hypothesis by associativity. Only after summing
the integrals does `observed_low` use the upper bound $b$ on the total
mass. Together the estimates give

$$
|\mathcal J+w(1-k^{-2})|\le2048\delta/p,\qquad
\operatorname{Re}\mathcal J\ge-(2\ell/k^2+\alpha/p)b.
$$

Here $1824$ was rounded up to $2048$ so that `Polar.obstruction`
supplies the same estimate used by [Budget](../Accuracy/Score/Budget.lean).

## From the comparison to the query bound

[Lower](../Accuracy/Score/Polar/Lower.lean) applies this estimate to
the projected history coefficients. It reuses the pointwise
`projected_mass` and `projected_error` bounds of [Budget](../Accuracy/Score/Budget.lean)
and feeds their conclusions to [Parameters.impossible](../Accuracy/Score/Parameters.lean).
The cutoffs are fixed before dimension and history data are supplied.
For $\ell=\max(n,k^2)$ and $p=\gamma k^2/\ell$, one gets a contradiction
whenever $5\max(c_0,1)\sqrt\varepsilon\le\eta_0 p$.
Here $\gamma=10^{-30}$ and $\eta_0=10^{-16}$ are the constants
`Parameters.γ` and `Parameters.η`.

Consequently `Polar.lower` proves the same homogeneous-history
statement as [Score.lower](../Accuracy/Score/Lower.lean),
with $c=\eta_0\gamma/[5\max(c_0,1)]$ and $\varepsilon_0=(c/2)^2$.

[Physical](../Accuracy/Score/Polar/Physical.lean) carries this result
through to the original experiment. `Cut.lower_density` extracts the
homogeneous coefficients from the cut amplitudes. In
`Erasure.score_by_density`, the construction of the private records
supplies the degree, counting and mass estimates. Only the three tests
of `eq:scorehyp` are supplied by the experiment, as described in
[Erasure](Erasure.md). The constants are chosen before the dimension,
the procedure, the selected initial state of mass $w\in[1/3,1]$ and
the error parameter.

[Verification.ScorePhysical](../Verification/ScorePhysical.lean) compares
the Lean types of `Erasure.score_by_density` and `Erasure.score` and
checks the dependency chain through `Polar.scorelow`, `Polar.score_parts`
and `Polar.flat_parts`. It also checks that this chain does not use the
earlier lower-bound theorems from the [Gaussian proof](ScoreDirections.md).
