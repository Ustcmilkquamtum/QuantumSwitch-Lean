# Applications beyond the switch

This map follows the [Letter and Supplement, version 5](https://arxiv.org/abs/2611.10615v5).
The anchors below refer to `applications.tex` and `s4-applications.tex`.
[Verification.Applications](../Verification/Applications.lean) elaborates
the main signatures and checks the transitive axioms of the named results.
All declaration names below are relative to `QuantumSwitch`.

## The two readings of Letter Corollary 1

A deterministic procedure returning the isometric channel of some
dilation of each input could be used twice. [TwoCopies](../Paper/Exact/TwoCopies.lean)
gives the two invocations disjoint query names, and
[run_twice and no_single_isometry](../Paper/Exact/SingleProvider.lean)
derive the forbidden exact switch. This covers one deterministic use,
including zero queries. The statement permits the isometry to depend
on the unknown channel.

For a random isometry the experiment fixes a single draw across
both uses. [The joint test](../Verification/JointReference.lean)
allows the intervening channel, memory and a further reference.
[The two-use impossibility](../Paper/Exact/Dilation.lean) applies to any
such law. An averaged single output is a different operational test.
The visibility calculation below explains why its marginal alone
does not supply the required correlations. The [upper bound](Upper.md)
uses a shared Haar draw, with the same program supplying the two calls.

## S4 opening and Corollary S4.1

| Source | Lean result |
| --- | --- |
| Two environments in the 01 block, lines 8–19 | [Visibility.environment_cross](../QuantumSwitch/Stinespring/Visibility/FullBlock.lean) gives every matrix entry of the outer product, including independent row and column environment labels. [Visibility.interference and visibility_overlap](../QuantumSwitch/Stinespring/Visibility/Interference.lean) give the squared overlap after discarding both environments. |
| Common and independent draws | [Visibility.mean_append, mean_common, mean_independent and distinguish_plus](../QuantumSwitch/Stinespring/Visibility/Experiment.lean) give the one-call marginal, the two mean visibilities and the separating input. An arbitrary Haar column represents the random vector. |
| The joint experiment, lines 21–41 | [DilationLaw, commonUse and JointErrorAt](../QuantumSwitch/Stinespring/JointTest.lean) use a probability measure on dilations of the specified channel. The output is averaged before taking the distance. Both memory types and the additional reference are arbitrary finite types. |
| Exchange inequality and query count, lines 54–95 | [ABA.transfer](../QuantumSwitch/Stinespring/Transfer.lean) keeps the first environment across the intervention. [DilationCircuit.toSwitch_output](../QuantumSwitch/QueryComplexity/Provider.lean) evaluates the actual one-extra-query circuit. The public interface [exchange_bound](../QuantumSwitch/QueryComplexity/Dilation.lean) gives the cost comparison. |
| Exact impossibility and the two quadratic bounds, lines 43–51 | [Paper.common_dilation](../Paper/CommonDilation.lean) combines [Paper.Exact.costFor_zero](../Paper/Exact/Dilation.lean), the arbitrary-law lower bound and the matching common Haar bound. The fixed error satisfies $0<\varepsilon<1/2$. The law may depend on the unknown channel. |
| Two groups of samples, lines 97–120 | [DME.program_exact](../QuantumSwitch/Stinespring/Resources/Exact.lean) prepares the common-draw program. [DME.joint_error_batch](../QuantumSwitch/Stinespring/Programming/Ensemble.lean) bounds the error for every intervention. [Paper.Upper.parallel_program](../Paper/Upper/Program.lean) uses $2\lceil4\pi^2d^2/\varepsilon\rceil$ ordinary queries. |
| Prescribed coupling or extension, lines 122–127 | [Extension.forward, two_forward and referenced](../QuantumSwitch/Stinespring/Applications/Extension.lean) insert a fresh ancillary vector at each call and identify the resulting process with the common isometry. An isometric extension suffices. |

## S4.A. Learning

[Paper.learning_queries](../Paper/Applications.lean) quantifies over every
register of size $2^n$, each admissible $k$ above a uniform threshold, every
environment and every finite provider. Its hypothesis uses a representation
with at most $k$ Kraus operators. The same provider works for the entire
promised family. [Learning.Supplies](../QuantumSwitch/Stinespring/Applications/Learning/Provider.lean)
puts the hidden law before every intervention and allows a separate law for
each promised input channel.

* Lines 140–154 use [Learning.product_choi, product_rank and rank_le](../QuantumSwitch/Stinespring/Applications/Learning/Rank.lean).
  [Learning.kraus_iff](../QuantumSwitch/Stinespring/Applications/Learning/Kraus.lean)
  matches the Choi rank to the minimal number of Kraus operators by retaining
  the nonzero eigenspaces. [Learning.dyadic](../QuantumSwitch/Stinespring/Applications/Learning/Dimension.lean)
  gives $m^2\le k<4m^2$ and the required divisibility.
* Lines 155–172 have two compatible implementations. [Learning.restrict_output](../QuantumSwitch/Stinespring/Applications/Learning/Restriction.lean)
  checks the isometry obtained by fixing the auxiliary input and retaining
  its output. For the cost proof Lean first applies the full exchange
  circuit to the two product channels. [Learning.recover_switch](../QuantumSwitch/Stinespring/Applications/Learning/Target.lean)
  removes the identity spectator. [Learning.promised_switch and cost_reduction](../QuantumSwitch/Stinespring/Applications/Learning/Provider.lean)
  substitute one smaller query for each occurrence, including dummy calls.
  [Learning.relabel_switch](../QuantumSwitch/Stinespring/Applications/Learning/Coordinates.lean)
  and [Learning.arbitrary_switch](../QuantumSwitch/Stinespring/Applications/Learning/Arbitrary.lean)
  transport the reduction to any register with the stated dimension.
* [Paper.rank_promise, learning and full_rank](../Paper/Applications.lean)
  give the factored version, its dyadic instantiation and the endpoint
  $k=d^2$. The endpoint also works for arbitrary finite dimensions.
* Lines 174–175 use [Learning.choi_sample](../QuantumSwitch/Stinespring/Applications/Parallel.lean),
  a one-query circuit producing the normalized Choi matrix.

## S4.B and the Letter. Petz recovery

* [Petz.unitary_reversed and constant_no_inverse](../QuantumSwitch/Stinespring/Applications/Petz/Exact.lean)
  verify the opening examples. The same file proves `Petz.recovery_kraus`, `recovery_trace_support` and `recovery_reference`
  for arbitrary reference states, including singular ones. Trace preservation
  holds on the output support. The proof bounds the recovered reference by
  the original positive matrix and then proves equality of traces.
* Lines 179–194 use [Petz.adjoint_dilation, adjoint_extension, selected_eq and selected_tni](../QuantumSwitch/Stinespring/Applications/Petz/Adjoint.lean).
  Selecting the prepared ancillary state after the inverse coupling gives
  the adjoint divided by the environment dimension.
* Lines 196–216 use [Petz.output_matrix](../QuantumSwitch/Stinespring/Applications/Petz/Reference.lean),
  [Petz.support_output and cancel](../QuantumSwitch/Stinespring/Applications/Petz/Support.lean)
  and [Petz.recovery_eq and recovery_self_adjoint](../QuantumSwitch/Stinespring/Applications/Petz/Recovery.lean).
  Lean evaluates the recovery formula against product matrix units and
  cancels the inverse roots by trace duality. This also proves the formula
  for arbitrary unitary factors before specializing to a self-adjoint one.
* Lines 217–228 use [Petz.one_implements](../QuantumSwitch/Stinespring/Applications/Petz/OneCall.lean)
  and [Petz.witness_output, orthogonal, not_zero and exactly_one](../QuantumSwitch/Stinespring/Applications/Petz/Optimal.lean).
  A common supported witness suffices for the identity and the qubit flip.
  [Paper.petz_access and petz_separation](../Paper/Applications.lean)
  combine exact one-query recovery on the stated support with the quadratic
  access lower bound. The identity unitary already forces that lower bound.

The Letter labels the proposed no-go for optimal quantum error correction
as a conjecture. The formal results above concern recovery of the reference,
the specified product family and the cost of providing dilation access.
The cited results on near-optimality, QSVT and tomography are background.

## S4.C. Detector records

[Counting.adjoint_invariant, observable_sum, expectation and zero_outcome](../QuantumSwitch/Stinespring/Applications/Counting/Readout.lean)
use coordinates in the detector basis. [Counting.rotate_kraus, rotate_probability,
cancellation and probabilities_sum](../QuantumSwitch/Stinespring/Applications/Counting/Detector.lean)
check lines 232–251, including the fixed-outcome interference terms.

[Counting.no_count, count, positive, activity_eq, distinct_counts and no_identification](../QuantumSwitch/Stinespring/Applications/Counting/Angle.lean)
give the identity-channel example in lines 253–262. Any rule depending only
on the reduced channel takes the same value at all these apparatus angles.

[Counting.select_trace, block_adjoint, history_eq and zero_moment](../QuantumSwitch/Stinespring/Applications/Counting/Moments.lean)
verify lines 264–279 for arbitrary moment order. [Counting.activity_remainder and weak_coupling](../Paper/Applications/Weak.lean)
make the cited first-order approximation quantitative. For an invertible
no-count effect $G$, the remainder is the expectation of
$(I-G)G^{-1}(I-G)$. It is bounded by $2\lVert I-G\rVert^2$ when
$\lVert I-G\rVert\le 1/2$. The exact moment identities require no such
smallness condition.

## S4.D. Coherent feedback

[Shannon.coherent and marginal](../QuantumSwitch/Stinespring/Applications/Shannon.lean)
verify both equations in lines 283–301 with an arbitrary reference.
[Shannon.parallel and two_parallel](../QuantumSwitch/Stinespring/Applications/Parallel.lean)
and [Yoshida.batch_map_ref](../QuantumSwitch/Stinespring/Yoshida/Batch.lean)
give the exact averaged two-input circuit of lines 312–332. Both calls
use the same hidden rotation. For adaptive input timing the relevant
cost is [Paper.dilation_theta](../Paper/CommonDilation.lean). The discussion
of merging rates describes the cited protocol and adds no rate claim here.

## S4.E. Predicate measurement

[Projection.test_eq, select_entry, selected_adjoint, selected_square and reverse](../QuantumSwitch/Stinespring/Applications/Projection.lean)
prove the winning-subspace equations of lines 336–350. The matrix entry
formula retains every coherence between two winning outcomes, including
the private register. The last paragraph uses
[Extension.referenced](../QuantumSwitch/Stinespring/Applications/Extension.lean)
and [Paper.common_dilation](../Paper/CommonDilation.lean) for the two forward
calls available from a fixed unitary extension.
