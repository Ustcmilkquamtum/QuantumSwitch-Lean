# Exact simulation

[Theorem 1 of the Letter](https://arxiv.org/abs/2611.10615v5) is
[`no_exact_switch`](../Paper/Exact/Binary.lean). Its proof in Lean constructs
the normalized one-use average. [The binary audit](../Verification/Binary.lean)
also spells out the conclusion without the `Exact` abbreviation.

## Interface

* [`Register`, `Instrument`, `Circuit`](../QuantumSwitch/Circuits/Basic.lean)
  use finite basis types, arbitrary complex matrices and CP maps. The input,
  output and finite inventory of available names index each tree. A query
  consumes one name. A leaf requires the inventory to be empty. A branch sums
  the CP maps of its possible outcomes. Each child can have its own register.
  A fixed operation is an instrument with a single outcome.
* This is the decision tree presentation of S1.B. An outcome can select a
  particular unused name and output the input port tensored with the memory
  for that history. Keeping a classical outcome in the tree index implements
  the direct-sum record convention. The tree can include consecutive
  instruments and retain all their intermediate outcomes. It consequently
  also accommodates the history refinements used by the extraction proof.
* A [switch circuit](../QuantumSwitch/QueryComplexity/Switch.lean) has one
  name for each element of `Fin M ⊕ Fin N`. Filling the first group with
  copies of A and the second with copies of B is the last step in evaluation.
  The simulator is chosen before A and B. Exactness means equality on every
  input matrix. `Exact.reference` extends that equality to arbitrary finite
  reference systems.
* [`qSwitch`](../QuantumSwitch/Channels/Switch.lean) shares Kraus indices
  between the two orders. `switchMap_congr` proves representation independence,
  and `qSwitch_block_zero_one` evaluates the interference block.

## Statement map

| Source | Entry point | What is checked |
| --- | --- | --- |
| P.S2.1 | [`Circuit.extraction`](../QuantumSwitch/Circuits/Retention.lean) | Retain named calls and add arbitrary fixed preprocessing and postprocessing. The formula holds for independent linear fillings. |
| P.S2.2 | [`selected_pair_average`](../Paper/Exact/Average.lean) | Sample one name in each group, implement exactly two queries, and evaluate the mixture on the entire input channel. |
| P.S2.3 | [`physical_vector`](../Paper/Exact/OpenTensor.lean) | The support assumption on unitary pairs determines a unique tuple of fixed tensors on the unfilled wires. |
| P.S2.4 | [`no_one_use_unitary`](../Paper/Exact/Impossible.lean), [`no_one_each`](../Paper/Exact/QubitExact.lean) | Two positive dilution parameters lead to a contradiction even on unitary inputs. |
| P.S2.5 | [`dimension_transfer`](../Paper/Exact/Dimension.lean) | Replace each call on the full larger space by one query on the code or a dummy, preserving the counts. |
| P.S2.6 | [`exact_both_queries`](../Paper/Exact/Omitted.lean) | The omitted-input argument also works at complete error strictly below one half. |
| P.S2.7, P.T1 | [`no_exact_switch`](../Paper/Exact/Binary.lean) | For all d ≥ 2 and every finite M, N, no deterministic QC–CC circuit realizes the complete switch exactly. |
| P.S2.8 | [`no_exact_r`](../Paper/Exact/Many.lean) | Encode two control labels among all permutations, insert identities at the other inputs, and retain all queries to the selected two labels. |

## Proof choices

The [coefficient calculation](../Paper/Exact/Selection.lean) uses the first
coefficient in each of two variables. It applies the universal promise to
physical identity mixtures and proves the full finite-sum identity before
division. The [normalized average](../Paper/Exact/Average.lean) is the circuit
used in the main proof. The independent route `no_qubit_exact` uses the
unnormalized obstruction.

For S2.3 the formalization uses [finite unitary probes](../Paper/Exact/Qubit.lean)
and bilinearity in place of the analytic continuation step. The [normal form](../Paper/Exact/NormalForm.lean)
still assumes support only on unitary pairs. [Terminal normalization](../Paper/Exact/Terminal.lean)
and the [two order tests](../Paper/Exact/TwoSlot.lean) are derived from
the actual tree. First-order selection probabilities can depend on the input.

The dimension reduction uses a [two-outcome instrument](../QuantumSwitch/Circuits/Wrapper.lean).
A trivial storage register on the successful decode is suppressed. The
complement branch keeps the projected input and ignores the result of a
real query on a dummy. In particular the extended identity is a pinching.
The [encoded-switch identity](../QuantumSwitch/Channels/CodeSwitch.lean)
is simultaneous in the two control indices.

For S2.8 the control is the full permutation group on two designated labels
and r − 2 additional labels. The general target has proofs of [trace
preservation](../QuantumSwitch/Channels/OrderTrace.lean) and [Kraus
independence](../QuantumSwitch/Channels/ManySwitch.lean).
The [recovery identity](../Paper/Exact/PairChannel.lean) preserves the
off-diagonal block. It also applies when one or both selected counts vanish.

## Which circuit class is covered?

[The model review](ReviewModel.md) checks the conversions between a
finite history-dependent QC–CC instrument tree and the staged Lean
syntax, including stopping early, private memory, declared names and
impossible branches. The [two corollary readings](Applications.md)
include the [single deterministic isometry](../Verification/SingleProvider.lean)
and the [common random law](../Verification/Dilation.lean).

## Reproduction

Use the pinned toolchain and dependency manifest. After downloading the
Mathlib cache, run

```sh
lake build Verification.Binary Verification.Many
lake env leanchecker QuantumSwitch.Circuits Paper.Exact
```

The first command rejects an advertised theorem if its dependency list
contains an axiom outside `propext`, `Classical.choice`, `Quot.sound`.
The second replays the selected modules using the Lean kernel. It relies on
the same Lean implementation. Human review is still needed to check the
interpretation of the manuscript in the definitions.
