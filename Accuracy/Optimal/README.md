# Draft 3 of the accuracy note

[PDF](https://ustcmilkquamtum.github.io/dilation-catalogue/accuracy/draft-3/accuracy-note.pdf) · [Guide by result](../../Blueprint/ReviewOptimal.md) · [Public statements](../../Specifications/Note.lean) · [Expanded Lean checks](../../Verification/Optimal.lean)

For every $d\ge2$ and $0<\varepsilon\le1/4$, the optimal total number of calls for the quantum switch is $\Theta(d^2/\varepsilon^{1/3})$. This directory proves the new lower bound. The [three-batch construction](../TwoSidedCorrection) already gives the matching upper bound.

Start with [Theorem.lean](Theorem.lean). Its six theorems are in the namespace `QuantumSwitch.Accuracy.Optimal`.

| Theorem | Conclusion |
| --- | --- |
| `uniform_lower` | A positive absolute constant lower-bounds $(M+N)^3\varepsilon/d^6$ for every admissible adaptive circuit. |
| `cost_lower` | The rounded lower bound holds in the extended natural numbers. |
| `optimal_cost` | The switch cost is finite and satisfies both inequalities with absolute constants. |
| `pointwise_ratio` | For each dimension the quotient of the two finite costs is between positive multiples of $\varepsilon^{1/6}$. |
| `supremum_bounds` | The set of ratios is bounded above, with both estimates on the supremum throughout the stated interval. |
| `supremum_ratio` | The supremum is of order $\varepsilon^{1/6}$ as $\varepsilon$ tends to zero from above. |

[Ranges.lean](Ranges.lean) gives the two estimates with all hypotheses. [Join.lean](Join.lean) combines them, and [Consequences.lean](Consequences.lean) passes to the minima and the quotient. The public proof does not take either experiment as a hypothesis.

## Where to read the experiments

* [Moderate query counts](Moderate/README.md) explains S5.11, in which a final activation occurs with probability $1/L$.
* [Large query counts](Precision/README.md) explains S5.14, the common physical experiment and the comparison in the two orders.
* [Private records](Shared/README.md), [program measurements](Program/README.md) and [directions at arbitrary cuts](Directional/README.md) cover S5.6–S5.10.
* [Long moments](Moments/README.md) and [sector tails](Sectors/README.md) cover S5.12–S5.13. The [measurement tests](../../Verification/OptimalMeasurement.lean) include the extension to continuous outcomes.

To check the top-level claims in a configured checkout, run the following from the repository root.

```sh
lake --no-cache build Accuracy.Optimal.Theorem Verification.Optimal
```

The [full verification instructions](../../VERIFICATION.md) also cover the aggregate build, all auxiliary results, the transitive axiom audit, independent replay and comparison of the public statements.
