# Two-direction estimates in Draft 3, Lemma S5.10

[AllCuts.lean](AllCuts.lean) proves
`QuantumSwitch.Accuracy.Optimal.Directional.all_cuts`.
The constants are fixed before the dimension, circuit, input, prefix,
measurement and directions are chosen. For $k\ge 1$ and $L=q/k^2\ge 1$,
one choice of eight calibration orientations at dimension $k$ works
for all these choices. The cuts include the empty prefix, the output
of each A call, the output of each following B call and the final
output with its environment.

## Statements to inspect

[Complete.lean](Complete.lean) records all conclusions for one vector
in `Conclusions`. For the two distinct group labels $g,d$, let $F_z$ be
the vector after an external Kraus map $J_z$. The register $D$ of
dimension $k$ is the first factor of that map's output. In particular
the outcome can specify which external register becomes $D$ and how
it is identified with $\mathbb C^k$. The other output dimension may
vary with the outcome. The hypothesis on the total effect is
$\int J_z^\dagger J_z\,d\mu(z)\le I$.

The positive count $B_d(v)$ tests group $d$, the direction $v$ on
$X$ and a normalized Bell projector on $D,Y$. The signed operator
$C_{gd}(x,v)$ transfers the flag from $d$ to $g$ and the $X$ direction
from $v$ to $x$, with the same Bell projector. Both sum over released
sites. [Marks.lean](Marks.lean) gives their entries, including the
factor $1/k$ and zero action on a missing test. It also proves
$C_{gd}(x,v)^\dagger=C_{dg}(v,x)$.

| Claim | Lean statement |
| --- | --- |
| Both $\int\langle F_z,B_d(v_z)F_z\rangle\,d\mu$ and $\int\lVert C_{gd}(x_z,v_z) F_z\rVert^2\,d\mu$ are at most $C_1(1+L/k)$. | [`directional`](Result.lean) and [`directional_finite`](Result.lean) |
| Summing the squared transfer over an output basis costs at most $C_1(k+L)$. The proof allows any $k$ pairs of unit directions. | [`Uniform.basis` and `Uniform.finite_basis`](Readout.lean) |
| Two positive operators on the tape dominate both tests uniformly in the directions. The operator $P$ dominating the squared transfer satisfies $\operatorname{Tr}(\rho P^2)\le C_1(1+L/k)^2$. | [`Paid.uniform`](Uniform.lean) and [`setup_uniform`](AllLoads.lean) |
| For the count $N$ of joint $X,Y$ passes in one group, $\mathbb E e^{\theta N}\le e^{C_2 L}$. | [`db2`](Joint.lean) and [the exact distribution](Count.lean) |
| The Gaussian symbol satisfies $\mathbb E e^{\operatorname{Tr}(HZ)}\le e^{C_5(k+L)t^2}$ for every real $t$ with $\lvert t\rvert\le b$. | [`signed_moment`](SignedMoment.lean) and [`transform_exact`](Symbol.lean) |

[Observable.lean](Observable.lean) expresses measurability using the
coordinates of the directions and the matrix entries of
$J_z^\dagger (E_{ij}\otimes I)J_z$. This works even for
outcome-dependent output spaces. Given an integrable total effect,
the theorem proves integrability of both measured quantities and of
the output sum. Finite outcomes need no measurability assumptions.

## Proof route

1. [Calibration.lean](Calibration.lean) uses the eight-orientation
   [calibration theorem](../Shared/Calibration.lean) above its dimension
   threshold. Below it, reducing the fixed admissible loss fraction
   forces each factor projection to be the identity. A fixed increase
   in the calibration bound then permits the identity code for the
   remaining dimensions. [`complete`](Complete.lean) also supplies
   a measurable selector.
2. [Procedure.lean](Procedure.lean) builds the estimates from the
   actual isometries and private memory updates. [Budget.lean](Budget.lean)
   bounds the cost of the separate helper memories with a common
   threshold $\lceil 4kL/c\rceil$. [Exponential.lean](Exponential.lean)
   applies the same step estimate to a positive test and to the
   inverse signed probe. The latter's linear term vanishes on pulling
   back the future memory.
3. For the positive count there is a short alternative to a separate
   row-tail estimate. [Source.lean](Source.lean) moves the target group
   to a spectator and checks that the single-site exponential cost
   does not increase. A transfer now creates a target flag. Transfers
   at different sites create orthogonal flags. [Bell.lean](Bell.lean)
   proves that the pullback of the squared transfer is exactly
   $B_d(v)$. The signed estimate therefore controls this positive count
   as well. The separate joint-count moment is still proved in
   [Joint.lean](Joint.lean).
4. [Envelope.lean](Envelope.lean) constructs direction-independent
   bounds on the untouched tape before any measurement. [Measurement.lean](Measurement.lean)
   pulls these bounds through the external Kraus maps. The
   [integration theorem](../Outcome/Kraus.lean) then passes from
   weighted finite tests to general outcomes.
5. [Middle.lean](Middle.lean) factors a complete round into its two
   calls. The second call is an isometry on the outside systems, so
   every test on the released tape has the same expectation on
   either side of that call. [External.lean](External.lean) transfers
   all the conclusions across this equality.

## Verification

From the repository root with the pinned dependencies installed, run

~~~sh
lake build Accuracy.Optimal.Directional.AllCuts Verification.OptimalDirectional
lake env lean -DautoImplicit=false Verification/OptimalDirectional.lean
~~~

[OptimalDirectional.lean](../../../Verification/OptimalDirectional.lean)
checks five explicit signatures and audits 60 named declarations.
[Audit.lean](../../../Verification/Audit.lean) checks each theorem's
transitive dependencies against `propext`, `Classical.choice` and
`Quot.sound`.
