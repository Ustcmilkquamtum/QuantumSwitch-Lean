# Physical Wirtinger score in A.S2.1

The [analytical proof](Accuracy.md) uses a Gaussian variable before
passing from the score comparison to the query bound. The modules in
[Score/Wirtinger](../Accuracy/Score/Wirtinger) identify that calculation
with the functional $\mathcal J$ of the [fixed accuracy note](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/680d2b8a954161b2c81d67cceb33be5911af31be/docs/accuracy/accuracy-note.tex).
Lean names in this document use the namespace
`QuantumSwitch.Accuracy.Score.Wirtinger`. The audit is
[Verification.ScoreDirections](../Verification/ScoreDirections.lean).
[Verification.ScoreParts](../Verification/ScoreParts.lean) checks the
same integration identity for arbitrary continuously differentiable
responses and the coefficient generator.

## The physical derivative

For $C=K^\dagger K$, define
$B_{ij}=e_{ij}-\delta_{ij}I/k$. The code uses `center (elementary i j)`
for $B_{ij}$. [Direction](../Accuracy/Score/Wirtinger/Direction.lean)
takes the complex-linear part of the real Fréchet derivative,

$$
D_K f[V]=\tfrac12\bigl(df_K[V]-i\,df_K[iV]\bigr).
$$

`coordinate_sum` proves the sum over the complex matrix entries with
the conjugates held fixed. [Gram](../Accuracy/Score/Wirtinger/Gram.lean)
proves $D_K C[(K^\dagger)^{-1}B]=B$ and zero Wirtinger derivative of
each coefficient of the lifting field at every invertible $K$.
[Functional](../Accuracy/Score/Wirtinger/Functional.lean) defines
`J` as the complex integrand, with the factor $1/k$ and the trace
against $e_{ij}$ in `eq:scoreJ`. `center_exchange` moves centering from
the direction to the output without any symmetry assumption on the
derivative. [Ideal](../Accuracy/Score/Wirtinger/Ideal.lean) gives the
gradient matrix identity of `eq:scoregradient` and, at each such $K$,

$$
J((I-C)^T/k)(K)=-(1-k^{-2}).
$$

[Interior](../Accuracy/Score/Wirtinger/Interior.lean) proves the same
integral for any probability law concentrated on the invertible matrices
in `ideal_probability`. `average_ideal` checks the normalized integral
for the law used here.

## The probability space and the sign

Draw a standard complex Gaussian matrix $X$, weight it by a compact
cutoff $g(X)\in[0,1]$ of mass $Z_g\ge 1/2$, and divide by $Z_g$.
Independently draw $U$ with Haar law. The matrices tested are

$$
\sigma=(32\sqrt k)^{-1},\qquad
E=\frac p2(3I+\sigma X+\sigma X^\dagger),\qquad
K=U^T\sqrt{I-E},\qquad L=\sqrt E.
$$

On the support, $pI\le E\le 2pI$ and $K$ is invertible for
$0<p\le 1/4$. `point_test` and `point_unit` check these properties.
For a smooth matrix response $F(C)$, [Slice](../Accuracy/Score/Wirtinger/Slice.lean)
and `score_relation` prove the exact conversion

$$
\operatorname{score}_X(\operatorname{center}F(C(X)))
  =-\tfrac p2\operatorname{Re}J(F\circ C)(K).
$$

It is important here that the Gram differential is real-linear and
contains both tangent terms. The Wirtinger combination selects the
required direction. The ideal value of the real Gaussian score is
therefore $wp(1-k^{-2})/2$.

## Which averaging and integration steps are justified

[Orbit](../Accuracy/Score/Wirtinger/Orbit.lean) and
[Differentiation](../Accuracy/Score/Wirtinger/Differentiation.lean)
prove equivariance of the lifted fields and pass the derivative through
Haar measure for any globally $C^1$ matrix response. A continuous bound
on the product of a closed matrix ball and the compact unitary group
justifies differentiation under the integral.

For a homogeneous coefficient array $H$, [Branch](../Accuracy/Score/Wirtinger/Branch.lean)
constructs its polynomial `raw H`. It is equal to the physical marginal
whenever $L^\dagger L=I-C$. `raw_average` identifies the Haar average
as a polynomial `F H` in $C$. No inverse of a monomial Gram matrix
occurs. `raw_J` and `raw_low` give the physical Haar integral of the
original complex integrand and the constant $2\ell/k^2+\alpha/p$ of
`eq:scorelow` before any Gaussian averaging.

There is also a direct check of the calculation before taking the mean.
[Line](../Accuracy/Score/Wirtinger/Line.lean) restricts the derivative
to one complex line. [Product](../Accuracy/Score/Wirtinger/Product.lean)
proves zero contribution from the bra, and
[ProductRule](../Accuracy/Score/Wirtinger/ProductRule.lean) expresses
the derivative on the ket and the lost metric in `eq:scoreproduct`.
Each lost position contributes $L^{-1}B_{ij}L^{-1}$ on the actual
private vector. [Translation](../Accuracy/Score/Wirtinger/Translation.lean)
identifies the right differential with the sum of the insertions
$A B_{ij} A$ on the column words, where $A=C^{-1/2}$.
[Generator](../Accuracy/Score/Wirtinger/Generator.lean) verifies
`eq:scorehaar` on coefficients, including the negative term
$-k^{-2}D_{C^{-1}}$ and the bound $0\le D_{C^{-1}}\le 2qI$
for $q$ successes. The transpose in `translate_ket` accounts for the
action on the column of monomial values.

[Field](../Accuracy/Score/Wirtinger/Field.lean),
[Normalization](../Accuracy/Score/Wirtinger/Normalization.lean) and
[Parts](../Accuracy/Score/Wirtinger/Parts.lean) give integration by parts
for the responses used in the proof. The auxiliary score $S(X)$ satisfies

$$
gS=\frac{-2}{p\sigma k}\operatorname{center}
       \bigl(g\overline X-\partial_Xg\bigr),\qquad
\operatorname{Tr} S=0,\qquad
\mathbb E\|S\|_{\rm op}\le 4096/p .
$$

The derivative of the nonnegative cutoff vanishes at every zero by the
local minimum condition. This justifies defining $S=0$ there.

## One score on K for every continuously differentiable response

In `eq:scoreparts` the law and the operator field must be fixed before
the response is chosen. The auxiliary score $S(X)$ above may depend on
the whole Gaussian draw. The following steps pass to a single function
$T(K)$ of the physical success matrix.

1. [LocalInverse](../Accuracy/Score/Wirtinger/LocalInverse.lean)
   constructs a smooth local section of the Gram map near
   $C=K^\dagger K$. Put $R=(K^\dagger)^{-1}H/2$. The map
   $H\mapsto C+H+R^\dagger R$ has derivative the identity at zero.
   For a Hermitian output the input $H$ is Hermitian and the output
   is $(K+R)^\dagger(K+R)$. The real inverse function theorem gives
   the section.
2. [Descent](../Accuracy/Score/Wirtinger/Descent.lean) identifies
   the fibers of the Gram map on invertible matrices with left-unitary
   orbits. The Haar average of a $C^1$ response therefore descends
   locally to a $C^1$ function of $C$.
   [Layer](../Accuracy/Score/Wirtinger/Layer.lean) and
   [Localization](../Accuracy/Score/Wirtinger/Localization.lean)
   use a second cutoff $g(X/2)$, equal to one near the support of $g$.
   Its own support stays inside the positive definite region for $C$.
3. [GeneralParts](../Accuracy/Score/Wirtinger/GeneralParts.lean)
   proves integration by parts on the joint sample space.
   [Law](../Accuracy/Score/Wirtinger/Law.lean) and
   [Draw](../Accuracy/Score/Wirtinger/Draw.lean) normalize the
   Gaussian density, take the product with Haar measure and define
   the observed matrix. The physical law $\nu$ is its pushforward.
4. [Conditional](../Accuracy/Score/Wirtinger/Conditional.lean)
   conditions $S(X)$ on $K$. The Doob–Dynkin lemma expresses the
   conditional expectation as a measurable function $T(K)$. Its trace
   vanishes almost everywhere. Centering the representative gives
   zero trace everywhere. Conditional Jensen bounds the mean operator
   norm, and the trace pairing with every observable response has
   unchanged expectation.
5. [Integrability](../Accuracy/Score/Wirtinger/Integrability.lean)
   and [PhysicalLaw](../Accuracy/Score/Wirtinger/PhysicalLaw.lean)
   give a compact set of full measure on which
   $17pI/16\le E\le31pI/16$. For each dimension and $0<p\le1/4$,
   `score_parts` chooses $\nu$ and $T$ once. For every globally $C^1$
   matrix response $r$, both integrals exist and

$$
\int J(r)(K)\,d\nu(K)=\int\operatorname{Tr}[T(K)r(K)]\,d\nu(K),
\quad
\operatorname{Tr}T(K)=0,\quad
\int\|T(K)\|_{\rm op}\,d\nu(K)\le 4096/p.
$$

The note also specifies a smooth density with respect to flat complex
matrix volume. [ScoreDensity](ScoreDensity.md) verifies that construction
independently, including the two real Jacobians, the Gaussian cutoff on
Hermitian matrices, the physical gradient and both comparison estimates
for this one smooth density. The two constructions can choose different
test laws. Each fixes its law and score before the response is chosen.

## Final comparison

[Family](../Accuracy/Score/Wirtinger/Family.lean) forms the normalized
physical functional for an arbitrary fixed finite orthogonal sum.
`family_parts` gives integrability and equality of the two means.
[Observed](../Accuracy/Score/Wirtinger/Observed.lean) identifies the
normalized integral with the derivative of the summed physical marginal
$r(K)=\sum_j\operatorname{raw}(H_j)(K)$ on the same probability space.
In particular, `observed_eq` gives the marginal for every admissible
choice of $L$, and `functional_observed` proves

$$
\operatorname{functional}(u,H,s,p)
=\int J(r)(K)\,d\nu(K).
$$

The bounds `observed_target` and `observed_low` both apply to this
integral, with the same $u$ and $p$.
[Error](../Accuracy/Score/Wirtinger/Error.lean) tests the centered
response against the score before its trace part is removed. Its
weighted operator norm is bounded by $1024/p$. Thus a centered
trace-norm error $\delta$ implies

$$
|\mathcal J+w(1-k^{-2})|\le 2048\,\delta/p .
$$

[Theorem](../Accuracy/Score/Wirtinger/Theorem.lean) combines this bound
with the low-spectrum inequality. Multiplication by $p/2$ gives exactly
the same $1024\delta$ term and the same query-dependent term as in
`Score.obstruction`. The subsequent truncation estimates and the choice
of parameters in [Budget](../Accuracy/Score/Budget.lean),
[Parameters](../Accuracy/Score/Parameters.lean) and
[Lower](../Accuracy/Score/Lower.lean) apply verbatim.
