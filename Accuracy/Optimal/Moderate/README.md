# The rare final stage in Draft 3

[Theorem](Result.lean) · [Statement](../Ranges.lean) · [Circuit model](../../../QuantumSwitch/QueryComplexity/Switch.lean) · [Proof checks](../../../Verification/OptimalModerate.lean)

The theorem `QuantumSwitch.Accuracy.Optimal.Moderate.estimate` proves `ModerateEstimate`. Write $m=M+N$ for the circuit's total query count and $L=q/k^2$ for an integer padding parameter $q\ge m$. There are absolute constants $\delta,a>0$ and $k_0$ such that

$$
k\ge k_0,\quad 8k\le d,\quad 1\le L\le\delta k
\qquad\Longrightarrow\qquad L^3\varepsilon\ge a.
$$

The quantifiers cover every $d\ge2$, every $0<\varepsilon\le1/4$ and every `SwitchCircuit (.dim d) M N` satisfying `C.Simulates ε`. A single circuit must work for all pairs of memoryless channels and all reference systems. Earlier classical outcomes may determine which query comes next. The [complete error test](../../../QuantumSwitch/Channels/CompleteBound.lean) uses half the trace norm.

## Where the contradiction occurs

Start with [`circuit_observations`](Witness.lean). It constructs three real quantities from the circuit. The visible interference $V$ is accessible after discarding private systems. The terms $O(w)$ and $H(w)$ are the real parts of the averaged open and closed expressions in the note. Open terms keep two summation indices separate and closed terms identify them. A Boolean list $w$ records the extra pairs of marked slots. The empty list corresponds to the initial $A^+$ term.

Set $p=1/L$ and $\alpha=10^{-20}p$. Suppose $L^3\varepsilon\le 10^{-200}$.

* The ideal interference and the simulation error give $p\alpha^2/8\le V+4\cdot32^2\varepsilon$. Gaussian integration by parts compares $V$ with $\alpha^2 O([])$. Including the cutoff error gives $O([])>p/16$.
* Every marked pair has the wrong chronological order for one of the two control arms. A bound on these reversed pairs gives $H([])\le p/32$. The recurrence for $O$ adds two longer words, each multiplied by $\alpha^2$, and a controlled cutoff error. Iteration bounds the full expression by $O([])\le p/16$.

[`Upper.Band.first_lower` and `first_upper`](Deep/Break.lean) prove the incompatible inequalities. The last step of [`estimate`](Result.lean) uses the witnesses $\delta=10^{-44}$, $a=10^{-200}$ and $k_0=10^{150}$. These choices suffice for the proof and leave substantial slack.

## Proof index

| Step in the note | Lean entry points and what they establish |
| --- | --- |
| Padding and the two stages | [`schedule`](Protocol.lean) constructs one alternating protocol on $2q$ slots, valid across all frames and private metrics. [`query_isometry`](Oracle.lean) checks the two-stage channel. Only the last stage of the ideal path is rare. |
| Visible test | [`Correct.visible`](Visible.lean) extracts the cross block. [`Prior.Good.physical`](Overlaps.lean) realizes the sampled metrics. [`tested_visible`](EvaluationPath.lean) compares the measured interference with the [ideal mean](IdealMean.lean). |
| Gaussian cutoff | [`cut_exists`](Gaussian/Single.lean) uses a plateau at operator norm 24 and support within 32 in the scaled coordinates. [`Law.ideal`](Gaussian/Ideal.lean) proves the lower bound needed for interference. [`Law.ibp` and `Law.ibp_bar`](Gaussian/IBP.lean) include the errors of differentiating the cutoff. |
| Marked positions | [`initial_ibp` and `step_ibp`](DoubleIBP.lean) introduce the slot pairs. [`step_gap`](Recurrence.lean) controls the resulting recurrence. [`tested_initial` and `tested_step`](EvaluationPath.lean) specialize the bounds to the same experiment. |
| Depth and first rows | [`filter_branch_complete`](PrivateFilter.lean) accounts for both filter outcomes. [`screened_endpoint`](EndLoss.lean) bounds the loss from first-row cuts. [`close_depth` and `open_depth`](DepthBound.lean) bound the two expressions at every depth. |
| Squared arrays and occupied directions | [`restricted_bell`](RestrictedBell.lean) controls a Bell test with restricted support. [`history_rank`](BankCost.lean) bounds the dimension removed along a history. [`directional`](EnergyTrace.lean) controls the surviving tests. [`pass_estimate`](PassEstimate.lean) charges the losses. |
| Physical order | [`timing`](Timing.lean) separates derivative positions. [`timing_actual`](PhysicalTiming.lean) applies the result to actual queries. [`reverse_estimate`](Reversal.lean) bounds reversed pairs and [`signal_upper`](FrameMean.lean) combines both chronological orders by Haar averaging. |
| Numerical estimates | [`Upper.Band.choose`](Upper/Choice.lean) sets the first-row bounds to $h=\lceil128 kL\rceil$ and $g=128k$, with retirement thresholds $10^{40}h$ and $10^{40}k$. [`rate_bound`](Upper/Model.lean) gives a rate at most $10^7L$. [`Upper.Design.half`](Upper/Estimate.lean) supplies the bound needed for $H([])$. |
| Final induction | [`deep_error`](Deep/Scale.lean) controls the accumulated errors. [`iterate`](Deep/Iteration.lean) bounds $O(w)$ by $p(10^8L)^{j+1}(1+k^3/2^s)$ for word length $j$ and $j+s\le1+\lfloor\sqrt{k}\rfloor$. |

## Reproduce the checks

Run these commands from the repository root with its pinned Lean toolchain and dependencies.

```sh
lake build Accuracy.Optimal.Moderate.Result
lake build Verification.OptimalModerate
```

The [verification module](../../../Verification/OptimalModerate.lean) checks the theorem against an explicit statement with $q/k^2$ expanded. It applies [`Verification.checkTheorem`](../../../Verification/Audit.lean) to 49 named results. The check fails on a missing theorem or a transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. To inspect the final theorem in Lean, use

```lean
import Accuracy.Optimal.Moderate.Result

#print axioms QuantumSwitch.Accuracy.Optimal.Moderate.estimate
```

## Scope

The estimate controls the total count through the allowed padding. It gives no separate lower bound on $M$ or $N$. [`combine`](../Join.lean) uses $q=\max(m,k^2)$ in this range and the fixed-accuracy theorem to remove the padding. It uses the common choice $k=\lfloor d/(8K^2)\rfloor$ permitted in the note. The full uniform bound also needs the other budget range and a small-dimension argument.

Lean checks the displayed formal propositions. A reader comparing the proof with the note should pay particular attention to the complete error model, the private outcomes summed out of the visible test, and the direct comparison of the first coefficients used here. The proof needs only the one-sided interference estimate supplied by the cutoff calculation.
