# Six commuting observables in Draft 3, Lemma S5.13

[Theorem `Sectors.spectral_sectors`](Result.lean) gives all four tail estimates on one isometric realization of the purified state. [The independent test](../../../Verification/OptimalSectors.lean) spells out the quantifiers, the spectral projections and the powers of the dimension. The operational lower bound has its own proof. This directory verifies the auxiliary lemma separately.

## Statement and notation

Fix the number of orientations and the instrument calibration constants. The theorem chooses positive constants before the dimension, budget, metric, adaptive circuit, frames, tag, slots, cut or directions. It uses $L=q/k^2\ge 1$ and $\|Z\|_{\mathrm{op}}\le z\le c/\sqrt L$. The norm in this theorem is that of the physical cross block [`Precision.metric`](../Precision/Types.lean). The proof can dispense with the extra rearrangement bounds.

[The physical vector](Instant.lean) starts with any vector of squared norm at most one in the initial live register of a [deck](../Precision/Deck.lean). This register may include a reference. The [instrument](../Precision/Timeline.lean) keeps its private outcomes. [`restrictTag`](Ceiling.lean) selects an arbitrary deterministic subset of A slots. [`Instant`](Instant.lean) includes time zero, every completed round, and every cut between the A and B calls. [`after_memory`](Result.lean) allows a fixed contraction on the remaining systems.

The two Boolean choices are independent.

| Choice | `false` | `true` |
|---|---|---|
| Frame varied in [`scene`](Calls.lean) | $V_A$ | $V_B$ |
| Generator side in [`applyLetter`](Generators.lean) | $C$ on released A tests | $D$ on the full Haar field |

For either frame let $P(H,r)=\mathbf 1_{(r,\infty)}(H)$, where the cutoff is **strict**. In [`SpectralBound`](Exact.lean) the quantity `weight` is squared norm. The six observables and all their cutoffs commute. For every sufficiently large real $t$ the same coefficient vector $v$ satisfies

$$
\begin{aligned}
\langle v,e^{cN}v\rangle &\le e^{CkL},\\
\|P(h_D,tkL)v\|^2 &\le C e^{-ctkL},\\
\|P(S_E,t s_E)v\|^2 + \|P(S'_E,t s_E)v\|^2 &\le (C/t)^k,
\qquad s_C=k^2L,\quad s_D=k^3L .
\end{aligned}
$$

## Proof map

1. [Calls](Calls.lean) passes the adaptive private budget to the actual chain. [TestA](TestA.lean) and [RankOne](RankOne.lean) bound changes to $V_A$ at the stated radius. For $V_B$, [Box](Box.lean) varies only the fresh emission, [BoxGram](BoxGram.lean) computes both diagonal traces, and [Changes](Changes.lean) and [Transport](Transport.lean) bound a full call. [Beam](Beam.lean) repeats the same variable through the prefix. [Middle](Middle.lean) treats the intermediate cuts.
2. [Resolve](Resolve.lean) constructs one Haar realization before choosing directions. [Reduce](Reduce.lean) proves the cutoffs preserve this realization. [Generators](Generators.lean) identifies the collective matrix units and frame derivatives. [Count](Count.lean) and [CountMoment](CountMoment.lean) identify the occupation operator and its exponential.
3. [Shapes](Shapes.lean) and [Height](Height.lean) give the self-adjoint first-row matrix by summing Young projections weighted by the first-row length. Its spectral cutoff is exactly the complement of the row cutoff at the floor of the threshold. [RowPrice](RowPrice.lean) and [Decay](Decay.lean) give its exponential tail by a finite spherical average.
4. [Square](Square.lean) identifies each orientation and its adjoint product. [Charges](Charges.lean) and [Observable](Observable.lean) prove commutation. The formal proof bounds the powers directly. [Cost](Cost.lean) writes $S_C$ as a column Gram matrix and $S_D$ as a sum of $k$ diagonal compressions of a Gram matrix. [Quadratic](Quadratic.lean) applies the word estimate at length $2k$ to $S_E^k$. [Spectral](Spectral.lean) converts that moment to the two strict tails. This route verifies the claimed estimates without needing the intermediate highest-weight argument.

## Reproduce the checks

Run from the Lean project root.

```sh
lake build Accuracy.Optimal.Sectors.Result Verification.OptimalSectors
```

The verification target checks two expanded statements and audits 60 named results for transitive dependencies on axioms. [The audit](../../../Verification/Audit.lean) allows only `propext`, `Classical.choice` and `Quot.sound`.
