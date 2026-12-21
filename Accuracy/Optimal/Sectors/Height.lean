import Accuracy.Optimal.Sectors.Shapes

/-! # The first-row observable and its exact strict cutoff -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open scoped Classical

variable (L : Layers) (k n : ℕ) (X : Register)

def firstRow : CMatrix (X × Cloud L k n) :=
  ∑ μ ∈ diagrams L, (μ.rowLen 0 : ℝ) • shape L k n X μ

theorem firstRow_self : (firstRow L k n X).IsHermitian := by
  show (firstRow L k n X)ᴴ = _
  simp only [firstRow,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    star_trivial,shape_adjoint]

theorem firstRow_sector (μ : YoungDiagram) (hμ : μ ∈ diagrams L) :
    shape L k n X μ * firstRow L k n X =
      (μ.rowLen 0 : ℝ) • shape L k n X μ := by
  rw [firstRow,Matrix.mul_sum,Finset.sum_eq_single_of_mem μ hμ,
    Matrix.mul_smul,shape_square]
  intro ν _ hne
  rw [Matrix.mul_smul,shape_orthogonal L k n X hne.symm,smul_zero]

theorem firstRow_apply (f : ℝ → ℝ) :
    cfc f (firstRow L k n X) =
      ∑ μ ∈ diagrams L, f (μ.rowLen 0 : ℝ) • shape L k n X μ := by
  rw [← Matrix.one_mul (cfc _ _),← shape_total L k n X,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun μ hμ =>
    left_cfc (firstRow_self L k n X) (firstRow_sector L k n X μ hμ) f

theorem high_firstRow (ht : 0 ≤ t) :
    high (firstRow L k n X) t = rowAbove L k n ⌊t⌋₊ X := by
  rw [high,firstRow_apply,shape_weight L k n X
    (fun μ => indicator t (μ.rowLen 0 : ℝ)),rowAbove,oversized]
  refine congrArg (onFrame X n) (congrArg L.diag (funext fun i => ?_))
  rw [Young.rowCut_sum,← Young.schur_sum (Data k) (L.degree i),
    Finset.sum_filter,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ.rowLen 0 ≤ ⌊t⌋₊
  · have h : ¬ t < (μ.rowLen 0:ℝ) := (Nat.floor_lt ht).not.mp (not_lt.mpr hμ)
    simp [indicator,hμ,h]
  have h := (Nat.floor_lt ht).mp (not_le.mp hμ)
  simp [indicator,hμ,h]

end QuantumSwitch.Accuracy.Optimal.Sectors
