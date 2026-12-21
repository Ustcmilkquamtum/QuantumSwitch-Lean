# Private records and directional bounds in Draft 3

[Uniform statements](../Ranges.lean) · [Moderate budgets](../Moderate/README.md) · [Precision estimates](../Precision) · [Moment estimates](../Moments) · [Proof checks](../../../Verification/OptimalShared.lean)

The simulator has no access to the private measurement results. The proofs use them to control the records left by earlier calls while keeping the visible evolution unchanged. Start with the section *Measurements on the private records* of the note. Most declarations here are in `QuantumSwitch.Accuracy.Optimal.Shared`. The applications also use `Optimal.Moments` and `Optimal.Precision`.

The padded query schedule has $q$ pairs of calls. Write $L=q/k^2$, with $k$ the dimension of one private coordinate. The tape has $q$ positions, whereas the physical circuit has $2q$ slots. In Lean, `weight` is squared Euclidean norm. The Bell sums below use the unnormalized vector $\sum_i |i,i\rangle$. Divide their effects by $k$ for the normalized convention.

## Retiring directions

[`rowCut_fixed_iff_sym_zero`](RowLower.lean) characterizes the first-row bound $h$ by the vanishing of every symmetrizer on $h+1$ positions. This turns the condition into an explicit test on a tensor word. [`sphereRule_exists`](SphereRule.lean) and [`rowRule_exists`](RowRule.lean) supply finite weighted families of directions. Each family matches all of its required moments simultaneously.

* **Removing a full row.** [`SphereRule.kraus_complete`](Retire.lean) identifies the sum of the retiring effects with $1-\mathrm{rowCut}(R-1)$. [`SphereRule.kraus_negative`](Retire.lean) proves the damped inequality in `eq:ins-rd1`. It uses $R\ge\dim T$, $\|w\|\le1$ and $0\le\eta\le1/4$. The finite rule is chosen at degree $3R$.
* **One step.** [`Route`](Route.lean) distinguishes test, helper and ignored inputs, including separate failure records. For an active projection $Q$ and helper length $n$, [`route_complete`](RoutePull.lean) gives the total effect $1\otimes\mathrm{retained}(n,R,Q)$. [`route_support`](Route.lean) proves that every output lies in the next retained space. [`route_rank`](Rank.lean) bounds $R\,\mathrm{rank}(1-Q')+n'$ by $R\,\mathrm{rank}(1-Q)+n+1$. Starting with $Q=1$ and $n=0$, this gives at most $q/R$ lost dimensions.
* **Released occupation.** [`route_bound`](RouteBound.lean) propagates the potential for $p_h,p_a\ge0$, $p_h+p_a\le1$ and $p_a(e^\theta-1)\le p_h\eta$. [`ValueBound`](ValueBound.lean) bounds the initial potential by $e^{6\eta R}$ and the final potential below by the retained projection. This is the one-step argument behind `eq:ins-rd2`. For equal probabilities one can use $\eta=1/4$ and $\theta=1/8$. [`equal_split_tail`](RowTail.lean) gives the scalar bound $e^{-k}$ at row threshold $2048R$ when $k\le R$.

[Lemma S5.6](Auxiliary/Retirement.lean) is stated as `Auxiliary.retirement`. The same rule for every list length works for both modes, every finite horizon, all external dimensions, and arbitrary $p_h,p_a>0$ with $p_h+p_a\le1$. A [program](Auxiliary/Program.lean) can branch on any finite external Kraus instrument, skip a failed slot, or submit a wire and use its private outcome to choose the rest of the program. The [exact probabilities](Auxiliary/RoutingLaw.lean) include the two failure records.

* The [direction log](Auxiliary/History.lean) records actual unit vectors. In the first mode these are orthogonal and removed from the active space. In the second mode the space stays fixed. Both use at most $\lfloor q/R\rfloor$ retirements. The [damped inequality](Auxiliary/ActiveGate.lean) uses the direction along the projection of the ambient sample. A zero projection has zero amplitude.
* The [sum over terminal vectors](Auxiliary/Born.lean) preserves the squared input norm, including on subnormalized inputs. The [occupation exponential](Auxiliary/Occupation.lean) is exactly $\exp(\theta N_w)$. [The tail proof](Auxiliary/ReleaseRate.lean) takes $\theta=\min(1/2,p_h/(8p_a))$ and $C=\lceil32/\theta^2\rceil$. For $h\ge CR$, the weight of first row at least $h$ is at most $e^{-R}$ times the squared input norm.

## Gaussian measurement and common projections

[`collectiveIso`](Collective.lean) uses the sample convention `x (a,i) = Zᵢₐ`. Thus `array x` is $Z^\mathsf T$, and `collectiveK x` has entries $K_{ij}=\sum_a\overline{Z_{ia}}Z_{ja}$. The map on degree $n$ is $(Z^\mathsf T)^{\otimes n}B^{-1/2}$ with $B=\mathbb E K^{\otimes n}$. Wick expansion proves that the normalization commutes with every common matrix power.

For `eq:ins-cm` the [first moment](CollectiveFirst.lean) pairs $K_{ji}$ with the generator for $E_{ij}$. The [Laplace transform](CollectiveLaplace.lean) takes a positive definite $D=1-H$ and returns $|\det D|^{-b}(D^{-1})^{\otimes n}$, where $b$ is the dimension of the symbol. [`Layers.measureFirst` and `Layers.measureLaplace`](LayerMeasure.lean) use the same random matrix across degrees and multiplicities.

[Lemma S5.7](Auxiliary/Measurement.lean) is stated as `Auxiliary.collective`. The [readout](Auxiliary/Events.lean) assigns a positive effect to each Borel set, has total effect $I$, is countably additive, and is supported on positive matrices. The [two tests](Auxiliary/Transforms.lean) give the linear moment for every complex $H$ and the complex exponential identity for every Hermitian $H$ with $\lVert H\rVert<1$. The same arguments apply to direct sums and isometrically embedded invariant summands. For any total degree bound, [the Haar version](Auxiliary/HaarMeasurement.lean) constructs one linear map preserving all Haar pairings. The transform acts by right translation through $(I-H)^{-1}$, and the first moment uses the [right column derivative](Auxiliary/HaarAction.lean).

[`program_derivative_row`](ProgramRows.lean) applies this representation to a polynomial family indexed by histories. The hypothesis sums over histories **before** taking a supremum over tilt directions. For $k\le R$, $0<\tau\le1/4$ and $0\le\eta\le1/4$, the integrated squared row is at most $(112R/\tau)^2$ times the ordinary energy plus an allowance of $e^{-R}$ inside the same factor. The retired operator, active projector and output projector may depend on the history. [`ProgramTilt`](ProgramTilt.lean) defines the penalty and right translation.

[`Moments.tape_cut`](TapeCut.lean) supplies one projection for all free directions and symbols in [`TapeCut`](../Moments/ColumnCut.lean). For a chain controlled by $A\ge1$ and $L\ge1$, the proof takes $\theta=1/(2A)$ and interpolation coefficient $32/\theta^2+3$. The discarded weight is at most $e^{-kL}$ at every frame.

## Calibration and the two directions

[`Calibration.eight`](Calibration.lean) fixes eight orientations on $\mathbb C^k\otimes\mathbb C^k$, the first equal to the identity, **before** any factor projections are chosen. For $k$ sufficiently large, each factor may lose up to $ck$ dimensions, with $0<c\le1/2$. The [calibration conditions](CalibrationSpec.lean) impose range containment, $\sum_a O_a^\dagger C_a=8I$, uniform bounds $B\ge1$ on $C_a$ and $t_a$, and the product-vector error $B/\sqrt k$ for every ordered pair. Four unit vectors vary independently in `ProductBound`. The proof of `eq:ins-ac1` uses a [Haar moment estimate](Calibration/HaarMoment.lean), a [uniform low-rank estimate](Calibration/Frequency.lean) and [two corrections](Calibration/Code.lean).

[`Calibration.eight_measurable`](Calibration/Selection.lean) makes both $C_a$ and $t_a$ Borel functions of the full tuple of factor projections. The [closed graph](Calibration/SelectionGraph.lean) includes all product-vector tests. The witnesses lie in a compact ball. The [selector](Calibration/CompactSelector.lean) takes successively closer points of a fixed dense sequence and passes to their measurable limit. This works on the whole ambient matrix space, with the calibration constraints imposed on every admissible tuple.

[`direction_bell_subset`](DirectionBell.lean) realizes a finite, complete readout on the entire tape. Its factor is $k^2+|I|$ for any selected subset $I$. [`signed_estimate`](Signed.lean) handles the signed transfer in `eq:ins-signed-operator`. For $A\ge1$, $0<b\le1/2$ and $L\ge1$, it assumes the signed moment at $t=b\sqrt{k/(k+L)}$ and gives a second-moment bound $768(16(A+80)/b)^4(1+L/k)^2$. The proof constructs a common positive operator for all outcomes, so the directions can be chosen after the external measurement.

## Applying the bounds to the physical histories

| Use in the precision estimate | Lean entry point |
| --- | --- |
| The three good sectors $A.X,A.Y,B.Y$ | [`good_tail`](GoodTail.lean) works for $\sqrt{k}\le L$ and $6R\,\lvert\mathrm{Key}(K)\rvert\le HkL$. The two projections control every changed box and one further tape action. |
| Compensated link derivative | [`mixed_bound`](MixedBound.lean) uses both orderings of the coefficient indices for mixed polynomials. [`link_cost`](LinkCost.lean) gives factor $4K^4(qz/k)^2$ for a fixed slice of the captured output. |
| Non-star B derivative | [`Dark.cost`](Dark/Cost.lean) charges $4nk$ times the square root of the second moment of any fixed matrix. [`dark_cost`](DarkCost.lean) specializes this to $n=2q$. |
| Local B tests | [`b_local_price`](BLocalPrice.lean) takes $D=288$ for the single, double and free estimates with factors $D/k^4$, $D/k^5$ and $D/k$. [`coincident_price`](CoincidentPrice.lean) takes $D=144$ for the [input comparison and crude row bound](../Precision/InputPrices.lean). |
| Both derivatives at the same B slot | [`pair_price`](PairPrice.lean) gives $588/k^2$ times the unnormalized X test. [`Defect.Bill`](Defect/Bill.lean) separates the bright and dark contributions. |
| A transfer and derivative at the same A slot | [`insertion_price`](InsertionPrice.lean) bounds the reference sum by $Dq(kL)^2$ and the X sum on any block $I$ by $D\lvert I\rvert kL(k^2+\lvert I\rvert)$. [`Diagonal.Charge`](Diagonal/Charge.lean) gives the constant and [`Diagonal.Estimate`](Diagonal/Estimate.lean) controls the exceptional part. |
| Distinct slots and the final link | [`back_a_price`](BackA.lean) treats $s<r$ for the first change and $s\le r$ for the last. [`OffRow`](OffRow.lean) sums the squared rows. [`a_diagonal_cost`](ADiagonal.lean) uses the sufficient inequality $q^3z^2/k^2=k^2/(16L)\le kL^2$ for $z=(4kL^2)^{-1}$. |

## Reproduce the checks

Use the [repository toolchain](../../../lean-toolchain) and pinned dependencies. Run from the repository root.

```sh
lake --no-cache build Verification.OptimalShared Verification.OptimalAuxiliary
```

The [top-level check](../../../Verification/OptimalShared.lean) imports the checks for the [instrument](../../../Verification/OptimalSharedInstruments.lean), [moments](../../../Verification/OptimalSharedMoments.lean) and [calibration](../../../Verification/OptimalSharedCalibration.lean). The four files expand 15 statements and call [`Verification.checkTheorem`](../../../Verification/Audit.lean) on 75 named results. The separate [checks for Lemmas S5.6 and S5.7](../../../Verification/OptimalAuxiliary.lean) add seven expanded statements and 39 named results. Each named check verifies that the declaration is a theorem and that its transitive axioms lie in `propext`, `Classical.choice` and `Quot.sound`. The [uniform statements](../Ranges.lean) give the circuit-level quantifiers for which these lemmas are used.
