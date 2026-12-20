import QuantumSwitch.Haar.Dual.PieriPolynomial
import QuantumSwitch.Haar.ShapeProjection

/-!
# Identifying the positive projections with the polynomial ones

An arbitrary selected mixed coefficient is first restricted to the
parent shape ν. Its positive branch at μ gives the polynomial projection
onto the child shape μ. The negative term is orthogonal to all of them.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {n : ℕ} (ι : K ↪ T) {μ ν : YoungDiagram} {M : CMatrix (Space T (n+1))}

theorem branchPoly_zero (hs : SelectedColumns ι M) (hc : Equivariant M) (hb : ¬Branch μ ν) :
    evaluate ι (branchPoly ι M μ ν) = 0 := by
  rw [branchPoly_eval ι hs hc, positive_zero hb, Matrix.zero_mul]
  funext U
  simp [coeff]

variable [Nonempty T]

theorem parent_split (hn : n < Fintype.card T) (hs : SelectedColumns ι M)
    (hc : Equivariant M) (ν : YoungDiagram) :
    coeff (rho (n+1)) (amp T (schur T (n+1) ν) * M) =
      fun U => coeff (rho (n+1)) (negative T (n+1) ν * M) U +
        ∑ μ ∈ shapes n, evaluate ι (branchPoly ι M μ ν) U := by
  funext U
  rw [← pieri_sum hn ν]
  simp only [branchPoly_eval ι hs hc, Matrix.add_mul, Matrix.sum_mul, coeff,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.trace_add, Matrix.trace_sum]

omit [Fintype K] [DecidableEq K] in
theorem negative_test (ν : YoungDiagram) {p : Poly T K} (hp : p.IsHomogeneous n) :
    pairing (evaluate ι p) (coeff (rho (n+1)) (negative T (n+1) ν * M)) = 0 := by
  obtain ⟨N,_,he⟩ := raw ι hp
  rw [← he, ← pairing_swap, orthogonal _ (by rw [← Matrix.mul_assoc, negative,
    ← Matrix.mul_assoc, Q_idem]), map_zero]

theorem branch_projects (hn : n < Fintype.card T) (hs : SelectedColumns ι M)
    (hc : Equivariant M) (hμ : μ.card = n) (ν : YoungDiagram) :
    ProjectsShape ι n μ (coeff (rho (n+1)) (amp T (schur T (n+1) ν) * M))
      (branchPoly ι M μ ν) := by
  refine ⟨branchPoly_mem ι M μ ν,?_⟩
  intro p hp
  have he := level_homogeneous (shape_le_level (mem_shapes.mpr hμ) hp)
  have hc₁ := (regular_evaluate ι p).continuous
  have hc₂ (τ : YoungDiagram) := (regular_evaluate ι (branchPoly ι M τ ν)).continuous
  have hc₃ : Continuous (fun U => ∑ τ ∈ shapes n, evaluate ι (branchPoly ι M τ ν) U) :=
    continuous_finsetSum _ (fun τ _ => hc₂ τ)
  rw [parent_split ι hn hs hc, pairing_add hc₁ (coeff_continuous rho_continuous _) hc₃,
    negative_test ι ν he, zero_add,
    pairing_sum hc₁ (F := fun τ => evaluate ι (branchPoly ι M τ ν)) (shapes n) (fun τ _ => hc₂ τ)]
  symm
  rw [sum_eq_single_of_mem μ (mem_shapes.mpr hμ)]
  · rfl
  · exact fun τ _ hτ => shape_orthogonal ι hp (branchPoly_mem ι M τ ν) (Ne.symm hτ)

end QuantumSwitch.Haar.Dual
