# The large-budget converse in Draft 3

[Result.lean](Result.lean) proves
`QuantumSwitch.Accuracy.Optimal.Precision.estimate`. The statement
[PrecisionEstimate](../Ranges.lean) starts with a circuit for the quantum
switch on dimension $d$, with budgets $M,N$ and worst-case half-diamond
error at most $\varepsilon$. It supplies absolute $K\ge1$, $a>0$ and $k_0$.
Whenever $k\ge k_0$, $8K^2k\le d$, $d\ge2$, $0<\varepsilon\le1/4$ and
$q\ge M+N$, set $L=q/k^2$. In the range $L\ge\sqrt{k}$ the conclusion is

$$
a\le (L^3+kL^2)\varepsilon .
$$

The two powers matter when the dimension and the error vary together.
[Join.lean](../Join.lean) combines this estimate with the
[moderate-budget estimate](../Moderate/Result.lean).
[Theorem.lean](../Theorem.lean) gives the resulting dimension-uniform bound.

## A short path through the proof

Read [Reduction.lean](Reduction.lean) first. If the proposed inequality
fails, [Detection.lean](Detection.lean) produces a metric and a tag for
which a signal has modulus greater than $1/4$. For that same metric,
circuit and tag, [PaidSignal.lean](PaidSignal.lean) bounds its modulus by
$1/4$. The latter step uses eight squared costs, a vanishing identity,
a remainder bound and a common projection. Their precise types are the
fields of `Capture.Costs` in [Costs.lean](Costs.lean).

[PhysicalResult.lean](PhysicalResult.lean) proves `physical_costs` by
constructing this entire comparison from individual estimates.
[Uniform.lean](Uniform.lean) supplies those estimates and chooses the
constants before taking the circuit, the dimension or the tolerance.
[FromPhysical.lean](FromPhysical.lean) brings in the absolute calibration
code. The entry theorem has no input consisting of estimated costs,
a calibration code or a choice of a hard circuit.

| Operation in the proof | Where to inspect the construction |
| --- | --- |
| Restrict the input space and pad an adaptive schedule to $q$ pairs | [Protocol.lean](Protocol.lean), `schedule` |
| Build both channel isometries and compare the coherent outputs | [Channel.lean](Channel.lean), [Ideal.lean](Ideal.lean), [Coherence.lean](Coherence.lean) |
| Vary the off-diagonal metric and integrate by parts | [MetricDerivative.lean](MetricDerivative.lean), [Price.lean](Price.lean), [MeanSignal.lean](MeanSignal.lean) |
| Remove the instrument from the averaged single transfer | [Calibration.lean](Calibration.lean), [SignalEquation.lean](SignalEquation.lean), [Calibrated.lean](Calibrated.lean) |
| Connect a recorded run to the physical comb and an altered slot | [PairPhysical.lean](PairPhysical.lean), [PlanInsert.lean](PlanInsert.lean), [CaptureClose.lean](CaptureClose.lean) |
| Account for the two visible endpoints in each order | [HeadResult.lean](HeadResult.lean), [TailResult.lean](TailResult.lean), [ExchangeBound.lean](ExchangeBound.lean) |

## Which records are available

A pair consists of an $A$ call followed by a $B$ call. In Lean, $A_s$
precedes $B_t$ exactly when $s\le t$ and $B_t$ precedes $A_s$ exactly
when $t<s$. [TimeRows.lean](TimeRows.lean) encodes both inequalities.
[Filtration.lean](Filtration.lean) tracks the range of the unmodified
suffix. A change in `Last` at a particular time has zero pullback
through the current call. Changes with different last times are
orthogonal. [TestExtend.lean](TestExtend.lean) explains when a positive
test can use the full sum and how to charge a coincident term.

The helper memory is explicit in [Bank.lean](Bank.lean).
Each $A$ memory has its own orientation, group and choice of $X$ or $Y$.
At $B$ the two groups have separate raw $X$ memories, with a common
surviving $Y$ space. [Instrument.lean](Instrument.lean) gives the test
and helper branches, and [Setting.lean](Setting.lean) proves their
completeness after adding the residual branch. Earlier $B$ retirements
constrain the allowed $A$ outputs.

[Mask.lean](Mask.lean) constructs a single projection on the private
records. It fixes the ordinary state by [MaskFix.lean](MaskFix.lean).
In [FirstU.lean](FirstU.lean) it acts on an early $U$ derivative followed
by an $A$ mark. The output and input sides of the $X$ transfer have
their own surviving projections. [ABPrice.lean](ABPrice.lean) applies
the projection to the complete $AB$ action, then uses contractivity
on the other pieces.

## The two cost calculations

The positive tests use the unnormalized Bell operator $k\Phi$.
Consequently [LocalPrices.lean](LocalPrices.lean) has factors $k^{-4}$
and $k^{-5}$ for its first two squared costs. All these calculations
can be inspected with a fixed admissible link matrix. The averaging
over visible frames is part of the cost. In [AveragedCost.lean](AveragedCost.lean),
`CostsAtMost` includes an integrable upper bound. At the final step
`CostsAtMost.mass` uses integrability of the actual physical vector.

* For $AB$, [VanishAB.lean](VanishAB.lean) gives exact cancellation
  of the unprojected pairing. The projected cost uses the
  [early program](Program/Result.lean), [dark derivative](DarkEstimate.lean),
  [coincident defect and delayed rows](DelayedEstimate.lean).
  [OrderedEstimate.lean](OrderedEstimate.lean) bounds both orders of
  the free transfer for every selected set of last positions.
* For $BA$, [Remainder.lean](Remainder.lean) bounds the full pairing
  by $1/32$ for sufficiently large $k$. [CutRows.lean](CutRows.lean)
  isolates the coincident $A$ change and [CutTime.lean](CutTime.lean)
  proves which later terms can be added. [Segments.lean](Segments.lean)
  partitions the schedule into $k$ consecutive blocks of length at
  most $2kL$. [WithinBlocks.lean](WithinBlocks.lean) charges the current
  block and the reference tests. [CompletedBlocks.lean](CompletedBlocks.lean)
  extends the derivative while stopping the marks at the preceding
  block boundary. [BAPrice.lean](BAPrice.lean) combines all terms.

The [directional rows](ActualRows.lean), [signed rows](SignedResult.lean)
and [link correction](LinkResult.lean) are applied at a common end time.
In the completed blocks the link part has squared cost at most
$Cq^4 z^2/k^3$ before the Bell tests, with $z=1/(4kL^2)$. This is at most
$Ck^2L^2$ since $k\le L^2$. The formal proof also uses the direct
[coincident row bound](../Shared/ADiagonal.lean)
$Cq^3 z^2/k^2\le CkL^2$. Both fit the stated $L^3+kL^2$ budget.

## Checking the declarations

From the repository root, with the pinned dependencies installed, run

~~~sh
lake build Accuracy.Optimal.Precision.Result Verification.OptimalPrecision
lake env lean -DautoImplicit=false Verification/OptimalPrecision.lean
~~~

[OptimalPrecision.lean](../../../Verification/OptimalPrecision.lean)
checks three explicit signatures and audits the transitive dependencies
of 60 named theorems. It covers the physical comparison through
`physical_costs` and the final reduction `reduce`. Separate checks cover
the [full directional lemma](../Directional/README.md),
the [early program](../../../Verification/OptimalProgram.lean) and
[shared estimates](../../../Verification/OptimalShared.lean).
[Audit.lean](../../../Verification/Audit.lean) rejects a missing
declaration, a declaration of the wrong kind, or any dependency on
axioms outside `propext`, `Classical.choice` and `Quot.sound`.
