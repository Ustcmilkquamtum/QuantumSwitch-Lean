# From ordinary ABA to the query bound

The line numbers are in `s4-approximate-simulation.tex` of
[arXiv:2611.10615v5](https://arxiv.org/pdf/2611.10615v5#page=30).
The statements use the half trace norm on a joint output with an
arbitrary finite reference. The [norm audit](../Verification/InducedDiamond.lean)
also relates this convention to testing on general complex matrices.

## S3.A · Ordinary channel calls, lines 56–88

The [ABA circuit](../QuantumSwitch/Stinespring/Ordinary/Circuit.lean)
prepares the auxiliary wire in a pure state, routes the input through
three actual queries and restores the target wire. `joint_map` derives
the joint Kraus family from that composition. In `kraus_apply` the two
data amplitudes on the 0 and 1 branches are $B_j A_i$ and $A_k B_j$.
The unused wire carries $A_k\phi$ and $A_i\phi$, respectively.

After tracing out that wire, [the Gram calculation](../QuantumSwitch/Stinespring/Ordinary/Blocks.lean)
gives both diagonal compositions by trace preservation. In block 01
the coefficient for $(i,k)$ is $\langle\phi|A_i^\dagger A_k|\phi\rangle$.
[with_reference](../QuantumSwitch/Stinespring/Ordinary/Reference.lean)
calculates each of the three blocks for every pair of indices of an
arbitrary reference, including distinct indices. `unitary_factor` checks
the common auxiliary vector directly. `unitary_exact` even allows B to
be an arbitrary channel. See [the audit](../Verification/OrdinaryABA.lean).

## S3.B · Lemma S3.1, lines 90–161

The [wiring](../QuantumSwitch/Stinespring/Routing.lean) keeps the
environments of A's two calls in their chronological order.
[preExchange_apply and factor](../QuantumSwitch/Stinespring/Factorization.lean)
give the pre-exchange coefficients and the post-exchange factorization.
Swapping the two environment registers on control 1 aligns the target
Kraus label in the ket and bra. The common auxiliary vector has norm one.
[discarded_output and circuit_exact_with_reference](../QuantumSwitch/Stinespring/ABA.lean)
therefore give equality on the entire input, and `circuit_crossed`
identifies block 01. The [transfer argument](../QuantumSwitch/Stinespring/Transfer.lean)
applies to a common random isometry because the ideal result is the
same for every dilation of the channel. This is also Eq. (4) of Draft 2.

## S3.C · Theorem S3.2, lines 163–451

1. [decoder_twirl](../QuantumSwitch/Stinespring/Yoshida/Twirl.lean) and
   [batch_map_ref](../QuantumSwitch/Stinespring/Yoshida/Batch.lean)
   prove the identity for the shared Haar draw, including a spectator.
   [physical](../QuantumSwitch/Stinespring/Yoshida/Physical.lean) evaluates
   the implementation with the tensor power of the ordinary channel.
   The query upper bound thus includes the cited random dilation ingredient.
2. [The auxiliary trace](../QuantumSwitch/Stinespring/Resources/Trace.lean)
   retains coherence within a weight sector. [phase_orthogonal](../QuantumSwitch/Stinespring/Resources/Phase.lean)
   uses normalized Lebesgue measure on a full circle. [average_entry](../QuantumSwitch/Stinespring/Resources/Coefficients.lean)
   identifies each coefficient. [fixed_dilation, prepared and program_exact](../QuantumSwitch/Stinespring/Resources/Exact.lean)
   derive a pair of length-$L$ programs from $2L$ parallel calls. The
   program distribution couples the batches through the **same** dilation
   and phase. Only after conditioning are the samples independent.
3. [The flagged isometry and projection](../QuantumSwitch/Stinespring/Programming/Conditional.lean)
   give the exact reflection. [exact_decode](../QuantumSwitch/Stinespring/Programming/Decode.lean)
   proves cancellation of the global phase and discards the flag.
4. [step_reference](../QuantumSwitch/Stinespring/Programming/PartialSwap.lean)
   and [residual_eq and step_error](../QuantumSwitch/Stinespring/Programming/Residual.lean)
   give the partial-swap channel and its one-step error. The replacement
   term retains the reference marginal. [series_error](../QuantumSwitch/Stinespring/Programming/Iteration.lean)
   and [reflection_error](../QuantumSwitch/Stinespring/Programming/Accuracy.lean)
   use angle $\pi d/L$. [retrieval_error](../QuantumSwitch/Stinespring/Programming/Decode.lean)
   bounds each call by $2\pi^2 d^2/L$.
5. [joint_error_batch](../QuantumSwitch/Stinespring/Programming/Ensemble.lean)
   bounds the error after any intervening channel, including its private memory.
   The two-call bound is $4\pi^2d^2/L$. Averaging over the common law and
   choosing $L=\lceil 4\pi^2d^2/\varepsilon\rceil$ gives the desired error.
   [parallel_program, parallel_switch, one_query and qubits](../Paper/Upper/Program.lean)
   exhibit the preprocessing, retrieval and actual query budget. The
   preprocessing and postprocessing are chosen before the unknown channels.
   See [Verification.Upper](../Verification/Upper.lean).

## Corollaries S3.3 and S3.10, including the endpoint

[finite_switch](../Paper/Upper/Program.lean) works for each positive
tolerance on every nonempty finite target. The construction directly
covers general dimension. [The uniform bound](../Paper/Upper/Complexity.lean)
uses zero calls for errors at least one. [The combined theorem](../Paper/Approximate.lean)
pairs this construction with the [lower bound](ReviewPaperLower.md).

The threshold paragraph following Corollary S3.3 has a separate
[verification](../Verification/Threshold.lean). The circuit measures the
control, uses each query once in the measured order and returns the
control. Its output is the dephased switch. The [phase mixture](../Paper/Threshold/Phase.lean)
gives error at most one half. With both channels equal to the identity,
a plus control attains this value, giving [equality in diamond distance](../Paper/Threshold/Diamond.lean).
