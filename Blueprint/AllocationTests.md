# The six tests behind the allocation bound

The target is [Accuracy Note Draft 2, S3.2](https://github.com/Ustcmilkquamtum/dilation-catalogue/blob/680d2b8a954161b2c81d67cceb33be5911af31be/docs/accuracy/accuracy-note.tex).
This page follows the equations between `alloc-positive` and
`alloc-response`. All links in the table point into
`QuantumSwitch.Accuracy.Allocation.Test`. The [test audit](../Verification/AllocationTests.lean)
checks the types and transitive axiom lists. The [allocation audit](../Verification/Allocation.lean)
checks the conclusion for an arbitrary simulator.

## The experiment

The history $j$ fixes a query name, classical record, Kraus indices and
erasure pattern. Its word $w$ keeps the private erasure letters coherent.
There is one linear map $Q_{jw}$ on the inserted Kraus operator. Neither
the tags nor the two colors select different decompositions of that map.
The colors label disjoint copies of the data and flag subspaces. The
control bit is a separate register. [Signals.lean](../Accuracy/Allocation/Signals.lean)
defines all vectors with their normalization factors. A matrix represents
a bipartite vector, and `mass` is the squared Hilbert–Schmidt norm.

[Positive selection](../Accuracy/Allocation/Test/Selection.lean) expands a
positive subfamily at one named call. Each summand is dominated by the
circuit with independent replacements of probability $1/N$. The event
that just that call is replaced has probability
$N^{-1}(1-1/N)^{N-1}$. The [sharp comparison](../Accuracy/Allocation/Test/SharpPositive.lean)
proves the lower bound $1/(eN)$ including $N=1$. The subsequent numerical
estimates use $1/(4N)$. The input can be entangled with an arbitrary finite
reference. An ideal probability of zero costs at most $4N\varepsilon$
in the subfamily. The [coherent comparison](../Accuracy/Allocation/Test/Compare.lean)
introduces two factors of $1/\sqrt2$ for preparation and readout.

| Quantity | Checked upper bound | Argument |
| --- | --- | --- |
| Data weight | $8$ | [Data](../Accuracy/Allocation/Test/Data.lean) uses the $1/N$ ideal mixture weight, $N\varepsilon\le 1$ and Bell averaging. It also proves the estimate under the tilt. |
| Residual for each control and color | $128N\varepsilon$ | [Agreement](../Accuracy/Allocation/Test/Agreement.lean) tests the surviving amplitudes. [Remainder](../Accuracy/Allocation/Test/Remainder.lean) separates the orthogonal sectors. [Residual](../Accuracy/Allocation/Test/Residual.lean) applies the exact second Haar moment. |
| Retained input against shared flag | $16N\varepsilon$ | [Trial](../Accuracy/Allocation/Test/Trial.lean) through [Opened](../Accuracy/Allocation/Test/Opened.lean) use the tag, a phase and the first Haar moment. |
| Outside the visible sector | $4N\varepsilon$ | [Leakage](../Accuracy/Allocation/Test/Leakage.lean) first tests a full reset to a fixed final basis state, then restricts to the flag input and averages the two Bell indices. |
| Spare-state replacement | $16N\varepsilon$ | [Replacement](../Accuracy/Allocation/Test/Replacement.lean) compares the control outputs after a control flip. |
| Trace norm of the cross-response error | $88N^2\varepsilon + 16N\sqrt{\varepsilon}$ | [Theorem](../Accuracy/Allocation/Test/Theorem.lean) combines the two changes of vectors and the endpoint estimate. |

Each bound concerns a sum over the selected calls. The first five use
squared norms. [Test.tests](../Accuracy/Allocation/Test/Theorem.lean)
weakens these explicit estimates to the common constant $65536$ consumed
by the [scalar argument](../Accuracy/Allocation/Closure.lean).

## Preserving the correlations

* **Data residual.** For a fixed Haar column $x$ insert $|D_c,x\rangle\langle s|$.
  The ideal projection orthogonal to $x$ vanishes on every arm of the
  completion. [Reject](../Accuracy/Allocation/Test/Reject.lean) lifts that
  test to the actual histories. [HaarX](../Accuracy/Allocation/Test/HaarX.lean)
  proves both equalities in `alloc-x` for arbitrary finite memory. The
  factor $k/(k+1)$ costs at most two when inverted.
* **Rotated flags.** [Rotate](../Accuracy/Allocation/Test/Rotate.lean)
  proves contractivity using the orthogonality of the two initial and
  final spaces. The tagged amplitude is quadratic in the phase. Its
  odd part, divided by two in [Arms](../Accuracy/Allocation/Test/Arms.lean),
  extracts exactly the degree-one coefficient. [Orthogonality](../Accuracy/Allocation/Test/Orthogonality.lean)
  and [Coefficient](../Accuracy/Allocation/Test/Coefficient.lean) integrate
  over the unitary rotating the flag, recovering every input coordinate.
* **Relative phase.** [CrossProbe](../Accuracy/Allocation/Test/CrossProbe.lean)
  reads the off-diagonal corner of a tagged, normalized Bell input and
  doubles it. Complete trace distance controls its trace norm by
  $4\varepsilon$. [MarkedClose](../Accuracy/Allocation/Test/MarkedClose.lean)
  applies the endpoint bound $2N^2+N$ to scalar trace-norm dual tests.
  [Cancel](../Accuracy/Allocation/Test/Cancel.lean) and
  [Isolate](../Accuracy/Allocation/Test/Isolate.lean) subtract the
  two experiments with the same phase-dependent completion. The ideal
  reset is zero. The physical reset contributes at most $4N\varepsilon$.
  This gives $28N^2\varepsilon$ for a single contraction.
* **Normalization.** The output is quadratic in a Kraus operator and
  its conjugate. [Four](../Accuracy/Allocation/Test/Four.lean) takes the
  exact coefficient at the four phases $1,-1,i,-i$ and multiplies by
  two to undo the preparation factor. [Polarize](../Accuracy/Allocation/Test/Polarize.lean)
  gives $56N^2\varepsilon$ for the direct readout. In
  [Ideal](../Accuracy/Allocation/Test/Ideal.lean), row $u$ and column $v$
  read the Gram entry $\Gamma_{(0,v),(1,u)}=Z_{vu}$. The erasure
  contributes $p/k$ and the normalized Bell input contributes another
  $1/k$, yielding $(p/k^2)Z^{\mathsf T}$.
* **Final trace.** [Distances](../Accuracy/Allocation/Test/Distances.lean)
  identifies the same flag matrix on the two sides. The partial trace
  keeps the reference and flag registers. [Transfer](../Accuracy/Allocation/Test/Transfer.lean)
  proves the trace-norm cost $32N\varepsilon+16N\sqrt{\varepsilon}$.
  Combining the two errors uses only $1\le N$.

[HaarPhase](../Accuracy/Allocation/Test/HaarPhase.lean) also formalizes
the continuous phase averages in the source. In particular, the
undoubled first Fourier coefficient of the two completed ideal channels
is $(p/(2k^2))Z^{\mathsf T}$. [Verification.HaarPhase](../Verification/HaarPhase.lean)
checks the equality between the integral and the finite extraction.

The [top-level proof](../Accuracy/Allocation/Theorem.lean) constructs the
physical expansion and supplies every test. The small-product reduction
supplies the restrictions on $N\varepsilon$ and the erasure parameter.
These restrictions are absent from the final product theorem.
