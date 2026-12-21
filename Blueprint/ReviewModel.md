# Model and quantifier review

I checked the operational definitions against the source versions in
[sources.json](sources.json). The main comparisons use the Letter's
`setup.tex`, supplemental S1.B–C and S2.1 in `supp.tex`, S3 in
`s4-approximate-simulation.tex`, S4 in `s4-applications.tex`, and the
accuracy note in Section S1. I checked the LF-normalized SHA-256
values for these sources, including `classical-record-contraction.tex`,
`exact.tex` and `approx.tex`, against the manifest. The independent statements are
[Letter](../Specifications/Letter.lean) and
[Note](../Specifications/Note.lean). Their proofs are supplied separately
in [ProvedLetter](../Specifications/ProvedLetter.lean) and
[ProvedNote](../Specifications/ProvedNote.lean).

I looked for a simulator that could escape the lower bounds through a
choice of inventory, scheduling, private memory, intervention, error
metric or hidden law. I also checked whether an upper-bound witness had
access to resources beyond the stated ones. I found no unresolved
difference in the original twelve principal statements. The four new
Draft 3 specifications are covered by [the optimality review](ReviewOptimal.md).
Several formulations do
require equivalence arguments. The following sections identify those
arguments and their scope. This is a source review. I also wrote the
supplementary equivalence proofs discussed here and portions of the
underlying results, including the qubit obstruction, mixed response,
frame and rare-activation arguments and physical allocation interface.

## What is a query?

In [Basic](../QuantumSwitch/Circuits/Basic.lean) a register is a finite
orthonormal basis. There is no common upper bound on the auxiliary
dimensions. A `Circuit p X Y Ω` has one input, one final output and a
finite set of remaining names. Each name can have distinct input and
output ports. Querying it applies its map tensored with the identity on
all private memory and removes just that name. An instrument can change
the memory space, the next operation and the entire continuation for
each outcome. Its branches sum as CP maps. The constructors provide no
operation that interferes two different choices of the next name.
`run_cp` and `run_tp` apply to independent slot fillings. They impose
no equal-label promise.

Finite circuits and finite registers are essential here. Classical
outcomes are finite at each node. The source's next-name alphabet is a
finite subset of the unused names. The model does not address unbounded
loops, average query costs or controllers with unlimited external
classical storage. The manuscript fixes a finite resource inventory on
every run. It places no dimension-only or query-only cap on a particular
circuit's private registers.

### Full domains, history and recorded outcomes

The supplement at lines 162–201 gives one CP element per available name
at each ordered prefix. The working tree also allows several private
outcomes leading to the same next name or several measurements between
calls. I checked both directions of this change of syntax.

* [Syntax](../QuantumSwitch/Circuits/Named/Syntax.lean) defines `Named`
  with exactly the next-name instruments of the supplement, including
  their outcome-dependent memories. The only constructor at an empty
  inventory is a terminal channel. The reverse translation
  `Named.toCircuit` is literal.
* [Records](../QuantumSwitch/Circuits/Named/Records.lean) and
  [Fuse](../QuantumSwitch/Circuits/Named/Fuse.lean) store the extra
  classical outcome in the summand index of a direct sum and keep the
  quantum register within that summand. The read instrument is
  trace-preserving in aggregate on the entire direct sum. Its
  compressions annihilate the wrong summands and recover the right one,
  even after an arbitrary linear slot map.
* [Normalize](../QuantumSwitch/Circuits/Named/Normalize.lean) gives a
  single normalized tree before quantifying over the fillings.
  `Circuit.normalize` even permits changing a filling as a function of
  the preceding ordered list of names. [Paths](../QuantumSwitch/Circuits/Named/Paths.lean)
  isolates each ordered contribution by zeroing mismatched queries and
  preserves that contribution on every reference. The ordinary
  independent-fillings result is `named_iff_circuit`. The reference
  results use the physical memory extension of the tree.
  [Extraction](../QuantumSwitch/Circuits/Named/Extraction.lean) gives
  S2.1 directly in this grammar, including when several original
  prefixes have the same retained subsequence after
  [retention](../QuantumSwitch/Circuits/Retention.lean).
* The input normalization in the text is stated for positive matrices.
  [Total](../QuantumSwitch/Circuits/Named/Total.lean) proves equivalence
  with the complex linear identity on all matrices by polarization.
  [Expose](../QuantumSwitch/Circuits/Named/Expose.lean) constructs the
  channel with a separate classical outcome register and a direct sum
  of quantum outputs. Its off-diagonal outcome blocks vanish and its
  diagonal blocks recover the corresponding subnormalized operation,
  including an arbitrary entangled reference.
* An effective input space in S2.1 can be described by an isometry
  $V$ into the whole input. [Completion](../QuantumSwitch/Circuits/Named/Completion.lean)
  compresses to that space and redirects the missing trace
  $\operatorname{Tr}[(I-VV^\dagger)X]$ to a selected outcome in a fixed
  state. The extension is a full instrument and agrees on encoded
  inputs with any reference. No test on particular unknown boxes
  chooses the completion.
* [Ready](../QuantumSwitch/Circuits/Named/Ready.lean) first represents
  impossible outcomes by zero CP elements with zero-dimensional
  memories. [Positive](../QuantumSwitch/Circuits/Named/Positive.lean)
  replaces such memories by inhabited ones, preserving the complete
  tests, whenever the slot input spaces and the final output are
  inhabited. These conditions hold for the physical switch. The
  corresponding provider statement also covers the user slot.

### Counts and stopping

`Slots M N` is the disjoint sum of `Fin M` and `Fin N`. A completed
history exhausts every name. In particular, a zero count removes one
label entirely, and two zero counts give an ordinary channel. The
absence of one label is handled separately in
[Omitted](../Paper/Exact/Omitted.lean).

The note permits early termination within prescribed counts. In
[Budget](../QuantumSwitch/Circuits/Named/Budget.lean), a leaf with
unused names holds its live input as private memory, queries the unused
slots with fixed auxiliary states, and discards their outputs. This
preserves the whole output map for independent trace-preserving
fillings. Trace preservation matters for this identity. A dummy call to
a trace-decreasing map can change the mass. The separate grammar
equivalence for already exact inventories works for all linear maps.
[BudgetProvider](../QuantumSwitch/Circuits/Named/BudgetProvider.lean)
does the same after the user handoff. Only ordinary queries are padded.

## Target map and metric

The two orders with the **same** Kraus pair occur in
[Switch](../QuantumSwitch/Channels/Switch.lean). On control zero the
operator is $B_j A_i$, and on control one it is $A_i B_j$.
`qSwitch_block_zero_one` gives the interference block
$\sum_{i,j} B_j A_i \rho_{01} B_j^\dagger A_i^\dagger$.
`qSwitch_map_eq_ofKraus` checks independence from the chosen
representations. The simulation promise in
[QueryComplexity/Switch](../QuantumSwitch/QueryComplexity/Switch.lean)
then supplies the same memoryless channel at every name of its label.
One fixed tree must work for *all* pairs. There is no simulator choice
inside the pair quantifier.

The complete metric uses a factor $1/2$ and tests every state on the
input and an arbitrary finite reference. Three checks guard against
quietly weakening this norm.

1. [Diamond](../QuantumSwitch/Channels/Diamond.lean) recovers any
   reference test by a channel on the reference of a purification of
   input-sized auxiliary dimension. `CompleteBound.iff_diamond`
   identifies the model with QIT's stabilized state distance.
2. [Induced/Diamond](../QuantumSwitch/Channels/Induced/Diamond.lean)
   proves `CompleteBound.iff_all_matrices` for general complex input
   matrices. Positive and negative spectral parts handle Hermitian
   inputs. The Hermitian block matrix with $X$ and $X^\dagger$ in
   opposite off-diagonal blocks doubles both relevant norms. The result
   is
   $$
   \|((\Phi-\Psi)\otimes I_R)(X)\|_1\le 2\varepsilon\|X\|_1 .
   $$
   The unit-ball supremum is nonempty and bounded. For nonempty input,
   `diamondDistance_eq_half_induced` and
   `CompleteBound.iff_half_induced` give the half completely induced
   trace norm.
3. [Entry](../QuantumSwitch/Channels/Entry.lean) tests the maximally
   entangled state to recover each matrix-unit coefficient.
   `CompleteBound.eq_of_zero` recovers equality of whole channels.
   `SwitchCircuit.Exact.reference` gives every reference extension of
   an exact map equality.

The statement about a supremum over all channel pairs is a uniform
upper bound. The pointwise Lean formulation uses the same $\varepsilon$
for every pair. The test sets are nonempty in the stated dimensions
and all state distances are at most one.

## Common dilation and intervention

The fixed environment $E$ precedes the unknown channel.
[JointTest](../QuantumSwitch/Stinespring/JointTest.lean) uses a Borel
probability measure on actual isometries realizing that channel. Thus a
law cannot concentrate on invalid matrices or be the zero measure.
Point masses are admitted. An arbitrary family may depend on the
channel without any regularity assumption on this dependence.
[Room](../QuantumSwitch/Stinespring/Reference/Room.lean) identifies
exactly when such a family for every channel exists, for nonempty $T$.
The maximally mixed replacement needs Choi rank $d^2$. Conversely the
canonical environment of size $d^2$ embeds in any larger environment.
The lower bounds quantify over every admissible family. They do not
assert that one exists on an arbitrarily small environment.

The common-use channel wires one and the same isometry around a user
map $TE_1R\to TP$, with $P$ denoting the user's new memory $R'$.
The first environment is visible to the user. The single integral is
over the complete two-call output and is taken **before** the norm.
The proof of integrability and the state property of the mean prevent
fallback values of a nonintegrable integral from entering the criterion.
[Environment](../QuantumSwitch/Stinespring/Environment.lean) and
[Haar](../QuantumSwitch/Stinespring/Haar.lean) prove environment
unitary freedom and independence of the initial isometry. The base
isometry can therefore be the Choi-derived one even at rank below
$d^2$. [Canonical](../QuantumSwitch/Stinespring/Reference/Canonical.lean)
restates the criterion with the normalized unitary integral for every
initial isometry on the fixed canonical environment.

The [provider](../QuantumSwitch/Circuits/Provider.lean) has exactly one
handoff on each path. The time and the retained private memory may vary
with its earlier outcomes. The controller cannot inspect the user's
private registers. [Staged](../QuantumSwitch/Circuits/Named/Staged.lean)
gives the converse interpretation using an ordinary next-name tree
with one additional name for the user. The Choi entries of its
`connect` map contract all blocks of the user operation, including
off-diagonal memory entries. [Blocks](../QuantumSwitch/Circuits/Named/Blocks.lean)
and [Early](../QuantumSwitch/Circuits/Named/Early.lean) show that these
blocks reproduce the full staged action. Both conversions are uniform
in independent oracle fillings, the two user memories and the linear
intervention. `StagedNamed.Same.reference` covers every additional
untouched reference in the channel experiment.

`JointErrorAt` exposes a spectator $S$ in addition to $R,P$. In the
source that spectator can be carried inside the user's memories. The
two directions are [proved for arbitrary laws and adaptive providers](../QuantumSwitch/Stinespring/Reference/Criterion.lean).
One specializes to a trivial spectator. The other enlarges both user
memories by $S$, regroups their wires, and applies the enlarged
intervention that leaves $S$ untouched. This is uniform in all memory
sizes. It would require extra justification if the allowed user
memories were bounded in advance.

## Costs, schedules and the statements

[Minimum](../QuantumSwitch/QueryComplexity/Minimum.lean) takes the least
feasible natural budget, or infinity if none exists.
[NamedSwitch](../QuantumSwitch/Circuits/Named/Switch.lean) gives the
same exact simulation predicate at each pair of counts and the same
$Q$ and $Q^{(1)}$ in the next-name model with inhabited memories.
[NamedDilation](../QuantumSwitch/Circuits/Named/Dilation.lean) gives
the identical cost for any specified law in the operational joint test,
and the positive-memory version for the canonical $D$.
[The ABA reduction](../QuantumSwitch/QueryComplexity/Provider.lean)
reserves one external $B$ slot. The provider pays for its $q$ ordinary
$A$ calls, and the switch pays $q+1$ in total. The tester used by this
reduction is one admissible intervention within the universal joint
test.

| Independent statement | Operational check |
| --- | --- |
| P.T1, `exactSwitch` | All integers $d\ge2$ and finite $M,N$, including either count zero. The negation excludes one universal simulator. |
| P.C1, `exactDilation` | Every fixed $E$, law family and finite $q$ are covered for the common two-use task in S4. The deterministic one-use interpretation is checked separately in [SingleProvider](../Verification/SingleProvider.lean). |
| P.T2, `approximateSwitch` | The upper constant is independent of $d,\varepsilon$. [Complexity](../Paper/Upper/Complexity.lean) uses zero calls for $\varepsilon\ge1$. The quadratic constants and dimension threshold in the second clause may depend on fixed $0<\varepsilon<1/2$. The endpoint has its own [two-call example](../Verification/Threshold.lean). |
| P.C2, `approximateDilation` | The lower bound is uniform over environments and all laws. The matching upper bound concerns the common canonical Haar law. The ceiling and floor only express integer budgets. |
| A.S2.2, `oneQuery` | The $B$ call can occur adaptively. In $Q^{(1)}=m+1$ the lower bound already holds on $m$. The upper bound counts the extra call. $D$ is finite and obeys the same uniform two-sided scale. |
| A.S3.1, `twoBlocks` | An input-dependent initial instrument may choose the starting label. Either prescribed order attains the upper bound. [Blocks.uniform](../Accuracy/Blocks/Theorem.lean) checks all three minima. |
| A.S3.2, `allocation` | The product lower bound has no scheduling condition and also covers zero error. The bounded-minority consequence allows its constant to depend on the bound on the smaller count. |
| A.S4.1, `twoSided` | The integer threshold and constant precede the dimension and $L$. [Follows](../Accuracy/TwoSidedCorrection/FixedOrder.lean) fixes a single list of names and requires singleton instrument outcomes for the constructed circuit. |
| A.S5.1–3, `mixed`, `frame`, `rare` | The expressions are $MN(M+N)\varepsilon$, the maximum of the fixed-accuracy and frame scales, and the rare-activation scale. All three cover every $d\ge2$ and $0<\varepsilon\le1/4$ with absolute constants. |
| A.S6.1, `separation` | The finite costs are checked before converting to naturals. [Ratio](../Accuracy/Separation/Ratio.lean) proves strict positivity of the denominator and boundedness of the nonempty set of dimension ratios before using the supremum. The limit is from positive errors only. |

The lower bound for two blocks in
[Order](../Accuracy/Cut/Order.lean) requires the rule on every syntax
path. If one only imposes it on histories of nonzero probability,
[Prune](../Accuracy/Cut/Prune.lean) charges the trace at the first
forbidden prefix. [Violation](../Accuracy/Cut/Violation.lean) splits
the output into the two CP maps for allowed and forbidden histories,
checks their sum and the forbidden trace, and tests nullity with an
arbitrary reference. Positivity and trace preservation allow
[NullBranches](../Accuracy/Cut/NullBranches.lean) to replace those
zero-mass branches by legal continuations for the same inventory.
[Support](../Accuracy/Blocks/Support.lean) proves equal optimum costs
under these two readings, for both prescribed orders and for the
initial-instrument choice. The separate fixed-order certificate for the
two-sided upper bound is a sufficient condition on its explicit witness.

The twelve specifications reviewed here index the original main conclusions.
The supporting score lemma, correction lemmas and known-family result
are separately checked in [Erasure](../Verification/Erasure.lean),
[TwoSidedLemmas](../Verification/TwoSidedLemmas.lean) and
[Encoded](../Verification/Encoded.lean). In particular A.S5.4 assumes a
known encoding, a common preliminary reset and known activation
probability. Its circuit must still work for every pair of unknown
active channels. It does not assert a quartic guarantee for arbitrary
oracles.

The theorem and axiom checks for this review are
[Specifications](../Verification/Specifications.lean),
[InducedDiamond](../Verification/InducedDiamond.lean),
[JointReference](../Verification/JointReference.lean),
[Named](../Verification/Named.lean) and
[NullBranches](../Verification/NullBranches.lean).
The Lean checks verify the mathematical implications between the stated
definitions. Matching those definitions to the manuscripts is the
source-level part of this review.
