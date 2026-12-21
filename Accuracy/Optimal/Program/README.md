# A common measurement at an adaptive prefix

[Lemma S5.8 in the note](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf#page=55) · [Statement](Result.lean) · [Physical cut](Actual.lean) · [Checks](../../../Verification/OptimalProgramBound.lean)

The hidden frame $U$ is a Haar unitary of size $2k$. At an eligible stage the two orthogonally flagged branches have squared amplitudes $1/2$. One uses $U$. The other copies the input into a private group and coordinate, and offers that coordinate to the retirement procedure with probability $\rho$. This probability is fixed in $(0,1]$. We want one positive matrix measurement of the frame columns to work for both groups, even if later operations use the earlier private outcomes.

## What counts as a prefix

[Step.lean](Step.lean) describes a state by its expectation functional on all matrices on the retirement memory, with its classical label retained. Equality on all matrices preserves the off-diagonal terms in each quantum memory. A decomposition into terms is allowed at every step. This accounts for maps on other systems and for classical outcomes. An eligible call uses the sum of the two contributions after the orthogonal flags have been contracted. The alternative steps include a skip and an offer from a raw stage with no use of the frame.

[Generated](Averaged.lean) requires a polynomial terminal field and reachability of its expectation functional for **all** substitutions for $U$. Checking unitaries alone would be insufficient because the proof will replace $U$ by a nonunitary matrix. The count $n$ is the length of the prefix. [Thresholds](Result.lean) give $k\le R$ and $n\le kR$ from $n\le q$, $L=q/k^2\ge1$ and $R=\lceil C k L\rceil$ with $C\ge1$.

A history whose number of retired sites exceeds the slot count has zero weight by [Spent.lean](Spent.lean) and [Count.lean](Count.lean). This is needed when bounding the trace of the sum of retired projectors. No division by a branch probability is used.

## The comparison and exceptional event

1. Fix a group and a unit vector $w$. [Stretch.lean](Stretch.lean) chooses $\tau=\rho/(4+\rho)$. The increase $\tau/(1-\tau)=\rho/4$ on this ray is paid by the helper branch with potential parameter $1/4$. [Offered.lean](Offered.lean), [Copied.lean](Copied.lean) and [Eligible.lean](Eligible.lean) prove the inequalities in the presence of the retirement memory.
2. [Motion.lean](Motion.lean) iterates the one-step inequality before integrating over the Haar frame. [Averaged.lean](Averaged.lean) supplies the resulting exponential bound.
3. [Joint.lean](Joint.lean) represents the entire polynomial vector on one space of tensor powers. It takes slices only after fixing the degrees and rows. [Observation.lean](Observation.lean) proves the density is nonnegative and its integral equals the original Haar mass.
4. [Exceptional.lean](Exceptional.lean) controls the event defined by the sum of the two group scores. [Envelope.lean](Envelope.lean) converts a bound on this score into the two operator inequalities and the norm estimate on every surviving compression.

For each $u\ge1$, the exceptional set in [Simultaneous.lean](Simultaneous.lean) has total weight at most $2e^{-uR}$. The same set suffices for both groups and for all projections annihilating the retired spans. The compression bound is $(28/\tau)uR$. The measurement is fixed before $u$ is chosen.

## Relation to the physical experiment

[Actual.lean](Actual.lean) proves the result directly for the circuit prefix in S5.14. This instance uses $\tau=1/13$. It gets the tilted inequality from [the physical propagation](../Precision/Program/Average.lean). The main lower bound uses the integrated row estimate in [the physical program proof](../Precision/Program/Result.lean). Its checks are in [OptimalProgram](../../../Verification/OptimalProgram.lean). The general program estimate and the estimate at this specific cut are separately indexed.
