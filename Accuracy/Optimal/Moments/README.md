# Powers and measured columns

[Section S5.G](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=70) · [Lemma S5.12](LongMoment.lean) · [Expanded signatures and axiom checks](../../../Verification/OptimalMoments.lean) · [Measured symbol](../../../Verification/OptimalSymbol.lean)

A fixed direction and a direction chosen after a measurement give different questions. For a fixed pair of directions the proof estimates powers of a generator acting on the whole prefix. In a measured column the outcome can specify a new input direction. Bounding each of the $k$ output coordinates separately would lose a factor of $k$. The proof sums the column in the measurement space before paying for this choice.

## Reading the statement

A `Chain` has a released tape and a varying finite memory. The memory can contain the record pattern. The tape is untouched by the readout. A `Split` specifies the isometric sectors at each slot. The potential bound `Controlled` and the local estimates `Slot.Local` encode the two quantitative hypotheses on the process. [The physical specialization](../Precision/SectionWatch.lean) supplies them when the estimate is applied in S5.14.

* The reference scale is $H=q=k^2L$. For each fixed instrument bound $A\ge1$, the constants and the dimension threshold in [long_moment](LongMoment.lean) precede the choice of circuit, prefix, directions, phases and order $m$. The scalar estimates assume $L\ge1$ and $0\le z\le1/\sqrt{kL}$.
* For the measured column the additional range is $L\ge\log^2(2k)$. The theorem allows a general outcome measure, a different output space at each outcome, a subnormalized measurement independent of the Haar frame, and a direction whose coordinates are measurable up to null sets. It proves integrability of the cost along with the bound. The basis matrix satisfies $U^\dagger U=I$. The two distinct group labels may be interchanged.
* The finite statements [RecordEstimate and PrefixEstimate](Targets.lean) are convenient for the circuit proof. [RecordEstimate.lean](RecordEstimate.lean) works at a fixed frame. [PrefixEstimate.lean](PrefixEstimate.lean) gives the Haar estimate in both the logarithmic range and the range $L\ge\sqrt{k}$ used later.

## From a Haar field to a product estimate

[Expansion.lean](Expansion.lean) and [Holomorphic.lean](Holomorphic.lean) realize the polynomial field on a direct sum of tensor powers. The Haar Gram matrix accounts for the norm and null space. [Samples.lean](Samples.lean) implements right multiplication and [Wave.lean](Wave.lean) follows the generators under this identification. The sign of a record transfer and the orientation of the Haar derivative are specified in [Targets.lean](Targets.lean).

| Equations | What to check | Files |
| --- | --- | --- |
| (256)–(258) | Average pure powers, bound the first column, and treat the two orders of the generator block. | [Spherical](Spherical.lean), [Column](Column.lean), [GeneratorBlock](GeneratorBlock.lean), [Unified](Unified.lean) |
| (259)–(262) | Pass from pure tests to products by induction on the lengths. Commute an interfering factor and retain the double commutator. | [Levels](Levels.lean), [Bracket](Bracket.lean), [Mixed terms](MixNorm.lean), [Quadratic forms](MixForm.lean) |
| (263)–(264) | Insert one physical call, propagate the estimate through the prefix and remove the exponential weight. | [Slot update](PhysicalUpdate.lean), [Charge](Paying.lean), [Iteration](Iterate.lean), [Endpoint](EndpointCost.lean) |
| (265)–(266) | Recover both orientations by Fourier extraction. Control finite words after the substitution. | [Fourier](Fourier.lean), [Powers](PowerCost.lean), [Words](WordControl.lean) |
| (267)–(268) | Integrate polynomial matrix entries by parts. Keep the multiplication order in the recurrence. | [Gaussian entries](GramMat.lean), [Recurrence](MomentStep.lean), [Induction](Depth.lean), [Symbol](Extra/Symbol.lean) |
| (269)–(271) | Combine the column estimate with the tail, choose the order and integrate the measured cost. | [High column](HighColumn.lean), [Projection](ProjectionMean.lean), [Order](OrderBudget.lean), [Total](ChargeAll.lean) |

The internal scales may absorb constants depending on $A$. [Settings.lean](Settings.lean) and [ScaleChoice.lean](ScaleChoice.lean) specify them before the induction. [PowerCost.lean](PowerCost.lean) converts the final bound back to the scale of the statement.

## Two points about measurement

The proof of the measured column handles the projected first moment and the high moments of the original multiplication operator separately. [ProjectionCost.lean](ProjectionCost.lean) and [ProjectionMean.lean](ProjectionMean.lean) perform the compression. [ReadCost.lean](ReadCost.lean) controls the uncompressed powers. The proof directly estimates a second moment on the discarded component in [PayRead.lean](PayRead.lean). The separate [symbol theorem](Extra/Symbol.lean) checks the $4m$-th moment in (267) at every prefix for $1\le m\le k$.

[Steering.lean](Steering.lean) controls choices of direction for a finite outcome set. [Arbitrary.lean](Arbitrary.lean) passes from a finite family to an integral. The [closed-set argument](../Outcome/Cone.lean) applies to the pair consisting of the matrix effect and the scalar cost. [Kraus.lean](../Outcome/Kraus.lean) includes the integrability estimate. [WordMeasurable.lean](WordMeasurable.lean) and [OutcomeIntegral.lean](OutcomeIntegral.lean) prove the measurability required for the measured derivative itself. [Rotation.lean](../Outcome/Rotation.lean) removes the choice of orthonormal basis.

In S5.14 the sum can be restricted to an arbitrary deterministic set $I$ of slots. [Parity signs](SignWeight.lean) on its complement leave the selected transfers unchanged in expectation. The [directed row tests](../../../Verification/OptimalDirected.lean) check both row exponents with the actual circuit and a common readout.
