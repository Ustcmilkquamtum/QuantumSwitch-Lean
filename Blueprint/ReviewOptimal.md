# The uniform query bound in Draft 3

[Theorem index](../THEOREMS.md) · [Circuit model](ReviewModel.md) · [Lean statements](../Specifications/Note.lean) · [Proof entry points](../Accuracy/Optimal/Theorem.lean) · [Expanded tests](../Verification/Optimal.lean)

## Reading S5.5

Fix the dimension $d\ge 2$ and the worst-case half-diamond tolerance $0<\varepsilon\le 1/4$. A single simulator must work for every pair of channels. It may use earlier classical outcomes to choose its next call, and it may carry a quantum memory. [The error criterion](../QuantumSwitch/Channels/CompleteBound.lean) quantifies over auxiliary reference systems. The operational models of the Letter and the note use finite-dimensional registers and finite classical instruments, with no fixed upper bound on their sizes. Auxiliary measurements used only in the proof may have continuous outcomes.

Write $m=M+N$ for the total number of ordinary calls. The theorem puts the positive constant **before** all dimensions, tolerances, inventories and circuits.

$$
m^3\varepsilon\ge a d^6.
$$

In the proof, a round has one slot for each channel. At the start of a round the history determines which call to route to the active input. The remaining slot is fed a dummy input and its output is discarded. The [moderate experiment](../Accuracy/Optimal/Moderate/Witness.lean) and [large-budget experiment](../Accuracy/Optimal/Precision/README.md) start from the original adaptive circuit. Their integer $q\ge m$ counts pairs of slots. Neither $q$ nor $2q$ replaces $m$ in the conclusion.

### How the two ranges cover all costs

See [the quantified estimates](../Accuracy/Optimal/Ranges.lean), [the arithmetic argument](../Accuracy/Optimal/Join.lean) and [the uses of earlier results](../Accuracy/Optimal/Consequences.lean). Take $K$ from S5.14 and $k=\lfloor d/(8K^2)\rfloor$. This value of $k$ works in both experiments. For large enough $d$ we have $\delta k\ge\sqrt{k}$, where $\delta$ is the moderate-range constant.

| Case | Choice in Lean | Bound returned to the original circuit |
| --- | --- | --- |
| $m/k^2\le\delta k$ | Use S5.11 at $q=\max(m,k^2)$. | The fixed-error lower bound gives $m\ge c d^2$. Hence $m$ is at least a constant times $q$, including when padding was needed. |
| $m/k^2>\delta k$ | Use S5.14 at $q=m$. | Since $k/L<1/\delta$, the term $kL^2$ is at most $L^3/\delta$. |
| Smaller $d$ | Use the two-level mixed-response estimate of S5.1. | A positive lower bound on $m^3\varepsilon$ covers the whole finite range after rescaling the constant. |

In the first two cases $k$ is at least a constant times $d$. [The final proof](../Accuracy/Optimal/Theorem.lean) supplies both experiments without passing an estimate or cost bound as an assumption. The [comparison proof](../ComparatorChallenges/Note.lean) also checks the combination with the earlier public results.

## Reading the auxiliary lemmas

| Source | Mathematical operation | Guide and independent checks |
| --- | --- | --- |
| S5.6 | Retire an occupied direction, control both the charge and the exponential weight of the untouched test sites. | [Private instruments](../Accuracy/Optimal/Shared/README.md) · [Kraus inequalities and probabilities](../Verification/OptimalAuxiliary.lean) |
| S5.7 | Measure a positive matrix on tensor powers and Haar polynomial representations. | [Haar transform](../Accuracy/Optimal/Shared/Auxiliary/HaarMeasurement.lean) · [Checks](../Verification/OptimalSharedMoments.lean) |
| S5.8 | Use a common measurement across output labels, both groups and all thresholds. | [Prefix comparison](../Accuracy/Optimal/Program/README.md) · [General and physical types](../Verification/OptimalProgramBound.lean) |
| S5.9 | Fix eight rotations before the projections are chosen, then select the correction measurably. | [Borel selection](../Accuracy/Optimal/Shared/Calibration/Selection.lean) · [Checks](../Verification/OptimalSharedCalibration.lean) |
| S5.10 | Test a direction that may depend on the outcome on the other registers. | [Directions and arbitrary cuts](../Accuracy/Optimal/Directional/README.md) · [Checks](../Verification/OptimalDirectional.lean) |
| S5.11 | Activate the final stage with probability $1/L$ and compare the two chronological orders. | [Moderate range](../Accuracy/Optimal/Moderate/README.md) · [Checks](../Verification/OptimalModerate.lean) |
| S5.12 | Pair transfers with frame derivatives, first at fixed directions and then in a measured column. | [Long moments](../Accuracy/Optimal/Moments/README.md) · [Checks](../Verification/OptimalMoments.lean) · [Symbol moment](../Verification/OptimalSymbol.lean) |
| S5.13 | Construct commuting cutoffs and estimate the mass outside each sector. | [Spectral projections](../Accuracy/Optimal/Sectors/README.md) · [Checks](../Verification/OptimalSectors.lean) |
| S5.14 | Compare the two orders using one physical experiment with separate records. | [Large budgets](../Accuracy/Optimal/Precision/README.md) · [Physical comparison](../Verification/OptimalPrecision.lean) · [Endpoints](../Verification/OptimalEndpoints.lean) |

An estimate used by a particular circuit can require less than the corresponding auxiliary lemma. For example, [the actual prefix estimate](../Accuracy/Optimal/Program/Actual.lean) uses helper probability $1/3$. [The general theorem](../Accuracy/Optimal/Program/Result.lean) treats every fixed probability in $(0,1]$. The dependency lists in the [per-result records](../evidence/targets.md) distinguish a theorem used in a proof term from a separate theorem checked alongside it.

## Why the ratio in S6.1 is two-sided

[The fixed-order construction](ReviewTwoSided.md) supplies the upper bound for the switch. Theorem S5.5 bounds every feasible total from below, including the minimum. The formal argument first works with natural numbers extended by infinity. It proves finiteness before converting to real numbers, and proves that the dilation cost is positive before dividing.

For every allowed dimension and tolerance, the one-query restriction and access to a common dilation cost order $d^2/\sqrt{\varepsilon}$, whereas the unrestricted switch costs order $d^2/\varepsilon^{1/3}$. The common dilation uses the same hidden draw at both times, with arbitrary intervention. In the restricted switch cost the one call to the second channel is included.

The pointwise theorem bounds the quotient above and below by positive absolute multiples of $\varepsilon^{1/6}$. The result named `supremum_bounds` proves both inequalities over the whole interval after taking the supremum over $d$. The result named `supremum_ratio` gives the asymptotic statement at $0^+$. The earlier Draft 2 one-sided comparison is still checked. The four additional public contracts are `uniformLower`, `optimalCost`, `pointwiseRatio` and `optimalSeparation`. They concern total cost. They do not specify the optimal pair of budgets under every possible allocation constraint.
