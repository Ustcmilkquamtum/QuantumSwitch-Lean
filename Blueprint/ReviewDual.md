# Haar multiplication by a conjugate entry

This review covers two uses of a single Haar isometry. The new proofs in `QuantumSwitch.Haar.Dual` supplement the earlier differential proof. The two proofs share the polynomial, Haar, and Young-diagram libraries.

* **P.S3.6** in [the supplement to the paper](https://arxiv.org/abs/2611.10615v5) is the replacement-pattern error estimate. The parts reviewed here are `s4-approximate-simulation.tex` lines 1026–1121 for `eq:qh-inner` and `eq:qh-conjugate`, and 1157–1187 for `eq:qh-adjoint` and the non-branch case.
* **A.S5.Haar** is the project identifier for the unnumbered lemma “Multiplication by a conjugate matrix entry” in Accuracy Note Draft 2. The statement occupies `conditional.tex` lines 362–383 and the proof lines 385–468. The residual estimate is `eq:rare-dual`. The one-box formula follows from `eq:rare-content`. The proof of the rare-activation bound A.S5.3 resumes on line 470.

## What is measured

Let $D=|T|$, $k=|K|<D$, $W=U\iota$, and let $N<D$ be the degree before contraction. The code uses an arbitrary embedding $\iota:K\hookrightarrow T$ and normalized Haar measure on $U(T)$. The matrix action is

$$
\rho_N(U)=\overline U\otimes U^{\otimes N}.
$$

It acts on the distinguished output letter followed by a word of length $N$. A scalar coefficient is $\operatorname{Tr}(M^\dagger U^{\otimes N})$. Thus the matrix called $C_f$ in the paper corresponds to the adjoint of the padded matrix $M$. The accuracy note already uses the adjoint convention. For a family of input polynomials, the distinguished block of `stack ι M` at $(a,\iota u)$ is $M_{u,a}$ and all unused columns vanish.

[Estimate.lean](../QuantumSwitch/Haar/Dual/Estimate.lean) gives the central result `projection_formula`. It constructs the padded symmetric coefficients, a degree projection, the residual as a compressed mixed coefficient, the exact sum of its squared norms, and the reciprocal-gap estimate. The scalar and finite-vector statements are `residual_bound` and `vector_residual_bound`. They use the original $1/(D-k)$ and allow degree zero. [Orthogonal.lean](../QuantumSwitch/Haar/Dual/Orthogonal.lean) defines `DegreeProjection` by the homogeneous degree and orthogonality tests. For $N=0$ its representative must be zero.

## Ordinary and mixed Gram operators

| Step | Lean declarations | Relation to the source |
| --- | --- | --- |
| Distinguished letter | [Leg](../QuantumSwitch/Haar/Dual/Leg.lean) · `leg_trace`, [Representation](../QuantumSwitch/Haar/Dual/Representation.lean) · `rho_arm`, [Kernel](../QuantumSwitch/Haar/Dual/Kernel.lean) · `Q_insert`, `Q_idem` | Reindexing the last letter as the first matrix factor preserves traces. Bell insertion intertwines the two tensor actions. The complementary projector $Q$ kills all insertions. |
| Inverse on a branch | [Branch](../QuantumSwitch/Haar/Dual/Branch.lean) · `edge_eigen`, [Resolvent](../QuantumSwitch/Haar/Dual/Resolvent.lean) · `inverse_block`, [Close](../QuantumSwitch/Haar/Dual/Close.lean) · `close_inverse` | The difference of the two transposition sums acts by the added content. This determines the inverse of the last factor and its partial trace. |
| Coefficient pairing | [Pairing](../QuantumSwitch/Haar/Dual/Pairing.lean) · `ordinary_pair`, `mixed_pair` | Both pairings follow by expanding matrix coefficients in the corresponding Haar twirl. |
| Matrix coefficients | [Columns](../QuantumSwitch/Haar/Dual/Columns.lean) · `average_symmetric`, `coeff_average`, [Polynomial](../QuantumSwitch/Haar/Dual/Polynomial.lean) · `symmetric_tensor` | Both sets of positions are permuted together. The unused input columns stay zero. |
| Permutation traces | [FrameOperator](../QuantumSwitch/Haar/Dual/FrameOperator.lean) · `cycle_mean`, [Cycle](../QuantumSwitch/Haar/Dual/Cycle.lean) · `cycle_step`, [Gram](../QuantumSwitch/Haar/Dual/Gram.lean) · `cycle_scalar`, `gram_factor` | Closing a fixed letter contributes $D$. Closing a transposition involving the last letter shortens the permutation. This gives the Jucys–Murphy recursion and the product of $D+$ content. |
| Ordinary pairing | [Rebuild](../QuantumSwitch/Haar/Dual/Rebuild.lean) · `kernel_scalar`, `ordinary`, [Parseval](../QuantumSwitch/Haar/Dual/Parseval.lean) · `ordinary_inner` | This proves `eq:qh-inner` and `eq:rare-content` with weight $f^\lambda/h_\lambda=N!/\prod_{(i,j)\in\lambda}(D+j-i)$. |
| Mixed pairing | [Transpose](../QuantumSwitch/Haar/Dual/Transpose.lean) · `flip_shift`, [Integral](../QuantumSwitch/Haar/Dual/Integral.lean) · `mixed_integral`, [Mixed](../QuantumSwitch/Haar/Dual/Mixed.lean) · `mixed_compression`, [DualGram](../QuantumSwitch/Haar/Dual/DualGram.lean) · `dual` | Partial transpose on the extra letter makes a moved transposition a Bell insertion followed by contraction. Projection onto their common kernel $Q$ keeps only the permutations fixing the extra letter. |
| Negative dimension | [Ratio](../QuantumSwitch/Haar/Dual/Ratio.lean) · `factor_dimension`, `factor_ge`, [Weights](../QuantumSwitch/Haar/Dual/Weights.lean) · `fixed_coefficient`, [Fixed](../QuantumSwitch/Haar/Dual/Fixed.lean) · `fixed_scalar`, [Dimension](../QuantumSwitch/Haar/Dual/Dimension.lean) · `dual_dimension` | The inverse of the last-letter Gram factor contributes the inverse Weyl ratio on each surviving shape. |

[PermutationGram](../QuantumSwitch/Haar/Dual/PermutationGram.lean) also spells out the Gram matrix in the permutation basis used in the accuracy note. Let $V$ have the vectorized word permutations as columns and $G=V^\dagger V$. The trace of a permutation counts words that are constant on each cycle, including fixed points. Hence $G_{\sigma,\tau}=D^{\#(\sigma^{-1}\tau)}$. The theorem `cycle_synthesize` identifies multiplication by $G$ in these coordinates with the cycle operator on words. A word with distinct letters separates all permutations for $N\le D$, giving invertibility in `permGram_unit`. The theorem `mean_by_gram` gives the Haar twirl as $VG^{-1}V^\dagger$ after vectorization.

The code writes $D=d+1$ when isolating the last coordinate. It evaluates the same inverse permutation operator on an alphabet with an extra symbol, then restricts to the matrix block where this symbol occupies exactly the distinguished position. [Embedding](../QuantumSwitch/Haar/Dual/Embedding.lean) and [Compression](../QuantumSwitch/Haar/Dual/Compression.lean) justify this coefficient extraction. The extra symbol is absent from the original Haar space. Subtracting the two partial traces gives the scalar used in the mixed pairing.

For $\ell(\lambda)\le k$ the resulting ratio is

$$
F_\lambda
=\frac{h_{\lambda-e_D}}{h_\lambda}
=\prod_{j=1}^{D-1}\frac{\lambda_j+D-j+1}{\lambda_j+D-j}
\ge D-k.
$$

The proof uses Weyl's product with the last entry shifted by $-1$. Its trace in the full tensor-power model is $h_\lambda f^\lambda F_\lambda$. The use of the full permutation factor explains the multiplier $f^\lambda$ in the normalized Gram weight. In particular, a compressed matrix block has the weight $f^\lambda/(h_\lambda F_\lambda)$ in `dual_mass`. Removing the repeated identity on the permutation factor gives the denominator $h_{\lambda-e_D}$ in the paper's convention.

## The dual Pieri branches

The Lean construction replaces the appeal to the general classification of unitary representations by explicit invariant projectors in the required tensor products. For $N=n+1$, write $A$ for the Bell assembly and $E_{\mu,\nu}$ for the joint projection on the occupied diagram $\mu$ and full diagram $\nu$. The two types of summands are

$$
P^-_\nu=Q(I\otimes P_\nu),\qquad
P^+_{\mu,\nu}
=\left(1+\frac{\kappa(\nu)-\kappa(\mu)}{D}\right)^{-1}
 A E_{\mu,\nu} A^\dagger.
$$

* [Pieri](../QuantumSwitch/Haar/Dual/Pieri.lean) and [PieriSum](../QuantumSwitch/Haar/Dual/PieriSum.lean) prove self-adjointness, idempotence, orthogonality, invariance under $\rho$, and the exact resolution `pieri_filter`. The positive projection is zero for every non-branch. The Gram eigenvalue is strictly positive on an actual branch in the stated degree range.
* [PieriCharacter](../QuantumSwitch/Haar/Dual/PieriCharacter.lean) proves `positive_trace` at every unitary and `positive_dimension` at the identity. The dimension equals $h_\mu f^\nu$. Dividing the trace by $f^\nu$ gives precisely the ordinary child character.
* [Characters](../QuantumSwitch/Haar/Dual/Characters.lean), [CharacterInner](../QuantumSwitch/Haar/Dual/CharacterInner.lean), and [Multiplicity](../QuantumSwitch/Haar/Dual/Multiplicity.lean) give the character identity, the degree-zero case, and all multiplicities as Haar pairings. The negative characters have unit norm, vanish against all ordinary degree-$n$ characters, and are pairwise orthogonal for distinct parent shapes. Each removable box has overlap one with the tensor product character. Its other ordinary overlaps vanish.
* [PieriPolynomial](../QuantumSwitch/Haar/Dual/PieriPolynomial.lean) and [PieriProjection](../QuantumSwitch/Haar/Dual/PieriProjection.lean) construct the individual shorter polynomial and prove `branch_projects` against the same `ProjectsShape` tests used by the original Lean route. The proof retains the selected-column support under Bell contraction. This gives the dependence on $W$ directly and performs the role of averaging the unused column phases in the source.

## Residual and comparison

[Stack](../QuantumSwitch/Haar/Dual/Stack.lean) proves the exact Hilbert–Schmidt sum over the matrix units and excludes diagrams taller than $k$. [Lower](../QuantumSwitch/Haar/Dual/Lower.lean) identifies the entire polynomial part on the selected columns. [Parseval](../QuantumSwitch/Haar/Dual/Parseval.lean) proves `dual_mass` and contraction under the orthogonal compression on both sides. Together these prove `eq:qh-conjugate` and `eq:rare-dual` before any comparison with the earlier estimate.

[Comparison](../QuantumSwitch/Haar/Dual/Comparison.lean) uses the positive ordinary Gram weights to prove `polynomial_zero` and `degree_unique`. The latter gives pointwise agreement on every unitary completion. The theorem `degree_projects` then compares this candidate with [the energy projection](../QuantumSwitch/Haar/Projection.lean) and transfers its orthogonality to all polynomial degrees. Conversely, `project_bound` uses the dual estimate and the best-approximation inequality to bound the error for any supplied full polynomial projection.

The single-variable estimates above are independent of the choice of a circuit or its memory. The two-variable averaging and error accounting for the complete paper lemma remain in [Haar.Controls](../QuantumSwitch/Haar/Controls.lean). The exact Haar route here assumes the degree range in the two sources. The existing energy estimate also applies outside that range.

[Verification.DualHaar](../Verification/DualHaar.lean) checks ten public signatures and the transitive axiom dependencies of 79 declarations, including the comparison and the branch projections.

## Formal selection and the content correction

There are two additional derivations of the box-content denominator. Both start with equality in the polynomial ring. [FormalTensor](../QuantumSwitch/Haar/Dual/FormalTensor.lean) proves that every homogeneous polynomial is exactly `form ι M` for a symmetric matrix with the prescribed column support. [FormalShapes](../QuantumSwitch/Haar/Dual/FormalShapes.lean) proves that one can take $P_\nu M=M$ on a homogeneous Schur component of shape $\nu$. Here and below the parent degree is $n+1$ and $n<D$.

For a pair $(a,u)$, `pick M a (ι u)` fixes that pair at the last position of the two words. [Derivative](../QuantumSwitch/Haar/Dual/Derivative.lean) proves

$$
\partial_{a,u}\operatorname{form}(M)
=(n+1)\operatorname{form}\bigl(\operatorname{pick}_{a,\iota u}(M)\bigr).
$$

The proof marks each differentiated position and moves it to the last coordinate by a simultaneous permutation. Repeated occurrences therefore have their exact multiplicity.

1. **Bell compression.** [Entry](../QuantumSwitch/Haar/Dual/Entry.lean) proves that the normalized Bell arm applied to the product of the matrix unit and $M$ gives $\operatorname{pick}(M)/D$. The Gram eigenvalue on $\mu\nearrow\nu$ is $1+(\kappa(\nu)-\kappa(\mu))/D$. [Content](../QuantumSwitch/Haar/Dual/Content.lean) combines the two factors in `branch_content`. The theorem `direct_content` gives a nonzero denominator and both shape projections. For a non-branch, `pick_zero` kills the derivative block before any division and `direct_zero` proves both projected values vanish.
2. **Weighted Frobenius pairing.** [Frobenius](../QuantumSwitch/Haar/Dual/Frobenius.lean) adjoins the coordinate matrix unit, averages over simultaneous permutations and proves the coefficient adjoint with the exact factor $1/(n+1)$. [Weighted](../QuantumSwitch/Haar/Dual/Weighted.lean) proves `weight_ratio` from the hook-content product and then `weighted_adjoint`. The multiplier on the derivative pairing is
   $$
   \frac{f^\nu/h_\nu}{(n+1)f^\mu/h_\mu}
   =\frac{1}{D+\kappa(\nu)-\kappa(\mu)}.
   $$
   This is the coefficient calculation in `eq:qh-adjoint` and the argument following `eq:rare-content`.

[ContentComparison](../QuantumSwitch/Haar/Dual/ContentComparison.lean) proves the one-box Haar pairing `qh_adjoint`, selection by $\partial/(n+1)$ and pointwise agreement of the explicit branch representatives with the projections of [ShapeProjection](../QuantumSwitch/Haar/ShapeProjection.lean). In particular, `content_agreement` is the comparison with the differential proof. The direct branch calculation and the weighted Frobenius calculation do not invoke the old content estimate.

[Uniqueness](../QuantumSwitch/Haar/Dual/Uniqueness.lean) covers the last sentence of the proof of A.S5.Haar. For degree at most $D$, `formal_unique` turns zero Haar mass of the difference into equality in the polynomial ring. In particular, `formal_shape_unique` proves equality of any two formal representatives of the same Schur projection. This justifies taking derivatives before restricting to isometries.

[Verification.DualContent](../Verification/DualContent.lean) checks eleven signatures and the transitive axiom dependencies of 55 declarations for the permutation Gram matrix, both content calculations, and uniqueness.
