# Draft 2 review of the two-sided correction

**Finding.** The cubic error bound in A.S4.1 holds with the stated order
of quantifiers and ordinary queries. I found no missing estimate between
`eq:two-expand` and `eq:two-estimated`. The main change in the Lean proof
is how it groups the exponential series. The following checks explain
why that regrouping covers every term.

The line numbers refer to `accuracy-note.tex` in [the source manifest](sources.json).
Substituting `schedule.tex` into `tex/twosided.tex` reproduces the section
in that file. Write $t=1/L$, $J=\iota_\chi$, $P=VV^\dagger$, and suppress
identity factors on spectators. All norms below are operator norms unless
a trace norm is indicated.

## Inputs to the expansion

* **Port resource, lines 1340–1579.** The input weight of an edge
  $\lambda\to\mu$ is $w_\lambda^2/(d r_{\lambda i})$. Multiplying by
  $s_{\lambda i}^2$ gives $z_\mu^2 r_{\lambda i}/d$. The
  [profile estimates](../Accuracy/TwoSidedCorrection/ProfileCost.lean)
  keep this $1/d$ for the added box even when it leaves the support.
  The sixth moment and omitted mass average to $O(t^6)$ and $O(t^{13})$.
  [Choosing one size](../Accuracy/TwoSidedCorrection/ProfileSizes.lean)
  controls their sum. [Conditioning](../Accuracy/TwoSidedCorrection/ProfileCondition.lean)
  uses the same denominator on both sizes. Since $m\ge d^2$, the
  [polar isometry](../Accuracy/TwoSidedCorrection/PortPolar.lean) fits
  in the label space without additional padding. The [normalized witness](../Accuracy/TwoSidedCorrection/PortWitness.lean)
  gives the $O(t^3)$ encoding error, $\|H\|\le4$, $J^\dagger HJ=-hI$
  and $J^\dagger H^2J=2hI$.
* **Products, lines 1592–1707.** [Two insertions](../Accuracy/TwoSidedCorrection/Covariance.lean)
  give $\|H U HJ\|^2\le180\mu_4$ for rectangular contractions $U$
  acting trivially on the ports. In [the small dimension case](../Accuracy/TwoSidedCorrection/TensorBound.lean)
  the bound is $64\mu_4$. For $d\ge3$ the [reverse cycle](../Accuracy/TwoSidedCorrection/Contractions.lean)
  costs $d^2\mu_4$ by summing weighted trace inequalities, an alternative
  to partial-transpose interpolation. The [explicit Gram inverse](../Accuracy/TwoSidedCorrection/PermutationGram.lean)
  gives $d^2|\alpha_{cea}|,d|\alpha_{eac}|\le30\mu_4$, with the two
  cycles in the required order. These arguments establish the inputs
  to the [general product estimate](../Accuracy/TwoSidedCorrection/ProductChains.lean).

## Matching both numerators, lines 1749–1816 and 2020–2035

Set $G=Hp-pH$, $D=pHpH-HpHp$, $X=G+D$ and write the compressed
numerator as $\ell e^X r$, where $\ell=\ell_0+\ell_1$,
$r=r_0+r_1$, $\ell_0=J^\dagger$, $\ell_1=J^\dagger H$, $r_0=JV$.
The two substitutions are

| Draft equation | $p$ | $r_1$ |
| --- | --- | --- |
| `two-expand`, line 1781 | $P$ | $PHJV$ |
| `two-estimated`, line 2027 | $\widehat P$ | $V\widehat H_{\rm in}J$ |

The first row uses $V H_{\rm in}=PHV$. The second is
[exterior_eq](../Accuracy/TwoSidedCorrection/EstimatedNumerator.lean)
with factors $VC_\Pi^\dagger$ and $C_\Pi$ around one $H$.
[numerator₂](../Accuracy/TwoSidedCorrection/Taylor.lean)
retains exactly
$$
\begin{aligned}
N_2={}&\ell_0r_0+
  (\ell_1r_0+\ell_0 G r_0+\ell_0r_1)\\
 &+\ell_1G r_0+\ell_0D r_0+\tfrac12\ell_0G^2 r_0+
   \ell_1r_1+\ell_0G r_1 .
\end{aligned}
$$
Here $G$ has degree one and $D$ degree two in $H$. Two separate
remainders are necessary.

1. [exp_split](../Accuracy/TwoSidedCorrection/Exponential.lean)
   factors the tail starting at the third power of $X$ as $X T X^2$,
   with $T=\sum_{j\ge0}X^j/(j+3)!$ and $\|T\|\le e^{\|X\|}$.
2. The first three powers still contain higher degrees in $H$.
   [truncation_identity](../Accuracy/TwoSidedCorrection/Taylor.lean)
   gives their entire excess over $N_2$ as
   $$
   \ell_0Dr_1+\ell_1Dr_0+\ell_1Xr_1+
   \tfrac12\big[(\ell X-\ell_0G)Xr+
                     \ell_0G(Xr-Gr_0)\big].
   $$

[EdgeBounds](../Accuracy/TwoSidedCorrection/Taylor.lean) bounds
$\ell_1,r_1,\ell_0G,Gr_0$ by $u$ and
$\ell_0D,Dr_0,\ell_1X,Xr_1,XGr_0$ by $w$.
Thus $\|\ell X\|\le u+2w$ and $\|X^2r\|\le(1+2B)w$ for $B\ge\|X\|$.
The combined bound is
$$
\|\ell e^Xr-N_2\|
 \le (u+2w)e^B(1+2B)w+(5u+2w)w .
$$
[Ideal edges](../Accuracy/TwoSidedCorrection/IdealBound.lean) use
$P^2=P$. [Estimated edges](../Accuracy/TwoSidedCorrection/EstimatedEdges.lean)
use the two-insertion bound with $I,p,p^2$, retaining the square,
and with $VC_\Pi^\dagger$ and $pVC_\Pi^\dagger$ for the exterior.
For $\sqrt{2h}\le bt$, $\sqrt{180\mu_4}\le bt^2$ they allow
$u=5832bt$, $w=5832bt^2$ and [the uniform bound](../Accuracy/TwoSidedCorrection/EdgeEstimates.lean)
$B=144$. This proves a cubic remainder even with both programs open.

The manuscript's term count gives the same conclusion directly.
At power $k$, $X^k$ has at most $4^k$ words. The two exterior sums
give four choices and at most $2k+2$ copies of $H$ in total. For
each retained remainder word of degree at least three the product
bound therefore costs at most $C4^{2k+2}t^3$. With the estimated
operators one can first scale each $p$ by $1/2$ and each exterior
factor $C_\Pi$ or $VC_\Pi^\dagger$ by $1/6$. Undoing these scalings
costs at most $36\cdot 2^{2k}$, since each generator contributes at
most two copies of $p$. The resulting majorant is summable after
division by $k!$. Lean's factorization proves the same bound on the
total remainder without enumerating words.

## Cancellation and the cost of estimation

For $p=P$ the [ordered products](../Accuracy/TwoSidedCorrection/Generators.lean)
satisfy $(HPH+HGP)P=H^2P$, $(GPH+DP)P=0$ and
$G^2P=-PH(I-P)HP$. The compressed $H^2$ cancels the two linear
contributions. The [ideal polynomial](../Accuracy/TwoSidedCorrection/IdealBridge.lean)
is exactly $V+\tfrac12V(R-I)$ with
$R=I-(JV)^\dagger H(I-P)H(JV)$.

**Early program, lines 1824–1943.** For $n=d^2L$ the
[Choi variance](../Accuracy/TwoSidedCorrection/CompressedVariance.lean)
after sender compression is bounded by $2hd^2/n=2ht$.
The [row cutoff](../Accuracy/TwoSidedCorrection/EarlyProgram.lean)
at $32dL$ gives $\|C_\Pi\|^2\le33$ and
$d^4\|(I-\Pi)\iota_b\|\le t^4$. The
[middle projection](../Accuracy/TwoSidedCorrection/Cutoff.lean)
acts after the first insertion. Its loss includes twice the variance.
The [full Gram comparison](../Accuracy/TwoSidedCorrection/CutoffGram.lean)
includes one further variance, giving [bias and Gram errors](../Accuracy/TwoSidedCorrection/EarlyResource.lean)
of at most $8t^4$ and $80t^4+6ht$, respectively.

**Normalization, lines 2032–2056.** Before averaging either program,
[numerator_size](../Accuracy/TwoSidedCorrection/EstimatedNumerator.lean)
gives $\|N-V\|=O(t^2)$. The linear commutator compresses to zero.
The [whole-space Gram bound](../Accuracy/TwoSidedCorrection/PreparedNumerator.lean)
gives $\Delta=\|I-\widehat R\|\le1332b^2t^2\le1/2$.
[normalize_amplitude](../Accuracy/TwoSidedCorrection/Normalization.lean)
then gives
$$
\|N\widehat R^{-1/2}-N-\tfrac12 V(I-\widehat R)\|
 \le 2\Delta\|N-V\|+3\Delta^2=O(t^4).
$$
This order avoids exchanging compression with an inverse square root.
Now the [early mean](../Accuracy/TwoSidedCorrection/EarlyCompression.lean)
can replace the single rightmost correction in $N$.

**Late program, lines 1946–1999 and 2058–2097.** For the late embedding
$E$, the [swap variance](../Accuracy/TwoSidedCorrection/LateDilation.lean)
is $(d^2I-P)/n$. [Reflection symmetry](../Accuracy/TwoSidedCorrection/ClippingCompression.lean)
gives $\|pE-EP\|^2,\|E^\dagger p E-P\|\le t$ after clipping.
With $F(B)=J^\dagger HBHJ$ and $q$ the ideal projection lifted to the
late space, the five [compressed quadratic terms](../Accuracy/TwoSidedCorrection/RotationPolynomial.lean)
have the following individual bounds for their change under late compression.

| Term before the final $V$ | Bound |
| --- | --- |
| $F(I)p-F(p)$ | $16ht$ |
| $pF(p)-F(p)p$ | $48ht$ |
| $\tfrac12(F(p)p-F(p^2)-pF(I)p+pF(p))$ | $72ht$ |
| $F(q)$ | $2ht$ |
| $F(pq)-pF(q)$ | $24ht$ |

These are the conservative constants in [rotationQuadratic_comparison](../Accuracy/TwoSidedCorrection/LatePolynomial.lean).
The [product rule](../Accuracy/TwoSidedCorrection/ProgramComparison.lean)
uses two biases and $(E^\dagger A-aE^\dagger)(BE-Eb)$, hence its
constant is $3cd$ for factors with constants $c,d$. Applying $F$
costs $2h$. This retains all operator orders, including $F(p^2)$.
The total is $162ht$. [amplitude_bound](../Accuracy/TwoSidedCorrection/Amplitude.lean)
combines this with half the Gram error. The ideal quadratic term cancels,
leaving $(C_4+48)t^4+C_3t^3+165ht=O(t^3)$, where $C_4,C_3$ are the
normalization and exponential coefficients. [fixedAmplitude_bound](../Accuracy/TwoSidedCorrection/FixedAmplitude.lean)
instantiates the comparison for every isometry $V$.

## Physical construction, lines 2100–2222

[query_order](../Accuracy/TwoSidedCorrection/QueryOrder.lean) fixes
$B^n,A^m,B^{n+1}$ before either channel is given.
[Control zero](../Accuracy/TwoSidedCorrection/PhysicalZero.lean)
keeps the early program and feeds receiver $s$ to the live late call.
[Control one](../Accuracy/TwoSidedCorrection/PhysicalOne.lean)
stores the receiver outputs, sends the retained target to the live
call, then applies $\widehat U$ and $\mathsf F$ to select a stored
output. Both controls keep the label coherently.
[The early preparation](../Accuracy/TwoSidedCorrection/PhysicalPrefix.lean)
acts on accessible Choi registers. [The late block](../QuantumSwitch/Stinespring/Yoshida/Physical.lean)
uses ordinary calls with memory. Its [channel mean](../Accuracy/TwoSidedCorrection/BatchBound.lean)
uses one common dilation for the live and auxiliary outputs.
[aligned_kraus](../Accuracy/TwoSidedCorrection/PhysicalArm.lean)
reindexes discarded records by the retained label on both controls.
No gate needs access to a private record.

[Projection on one residual state](../Accuracy/TwoSidedCorrection/CommonProjection.lean)
recovers control zero exactly and control one to cubic accuracy.
In the [control-one overlap](../Accuracy/TwoSidedCorrection/LogicalOne.lean)
the encoding error adds to the amplitude error because the
[preceding map](../Accuracy/TwoSidedCorrection/ReadoutPrefix.lean)
is an isometry. This is where $Z^\dagger\mathsf F$ supplies the left
factor $J^\dagger(I+H)$.
For amplitude error $a$ the residual effect costs at most $2a$.
[The joint trace-norm bound](../Accuracy/TwoSidedCorrection/JointError.lean)
is $4a$ with arbitrary reference, so the half-distance is at most $2a$.
[The ideal slices](../Accuracy/TwoSidedCorrection/IdealSwitch.lean)
use the same Kraus pair across both controls. The bound survives averaging.
[fixed_length](../Accuracy/TwoSidedCorrection/Theorem.lean) includes the live
call in $m+2n+1\le(4d^2-d)L+1$. The [absolute threshold and rounding](../Accuracy/TwoSidedCorrection/Parameters.lean)
give the stated uniform bound for $0<\varepsilon\le1/4$.
