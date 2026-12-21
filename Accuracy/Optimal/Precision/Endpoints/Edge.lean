import Accuracy.Optimal.Precision.OrderedBounds
import Accuracy.Optimal.Precision.OrderRows

/-! # Removing an endpoint lens before averaging the row norm -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

open World Target

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] in
theorem at_row (M : MarkArray k X) (v : Fin k × X → ℂ) (i : Fin k) :
    (fun x => (MarkArray.endpoint M *ᵥ v) (i,x)) =
      ∑ j : Fin k, M (i,j) *ᵥ (fun x => v (j,x)) := by
  funext x
  simp [MarkArray.endpoint,Matrix.sum_apply,Matrix.kroneckerMap_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Finset.sum_apply,columnUnit,unitEntry,ite_mul]

omit [DecidableEq X] in
theorem row_weight (M : MarkArray k X) (v : Fin k × X → ℂ) :
    weight (MarkArray.endpoint M *ᵥ v) ≤ (k:ℝ) *
      ∑ m, weight (((1 : CMatrix (Fin k)) ⊗ₖ M m) *ᵥ v) := by
  rw [weight_prod,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [at_row]
  refine (weight_sum_le _ _).trans ?_
  rw [Finset.card_univ,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg k)
  rw [weight_prod (((1 : CMatrix (Fin k)) ⊗ₖ M (i,j)) *ᵥ v)]
  have he : M (i,j) *ᵥ (fun x => v (j,x)) =
      fun x => (((1 : CMatrix (Fin k)) ⊗ₖ M (i,j)) *ᵥ v) (j,x) := by
    funext x
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]
  rw [he]
  exact Finset.single_le_sum (f := fun z => weight fun x =>
    (((1 : CMatrix (Fin k)) ⊗ₖ M (i,j)) *ᵥ v) (z,x))
    (fun _ _ => weight_nonneg _) (Finset.mem_univ j)

theorem row_lens (M : MarkArray k X) (W : Matrix Y (Fin k) ℂ) (h : Wᴴ * W = 1)
    (v : Y × X → ℂ) :
    weight (MarkArray.endpoint M *ᵥ (Wᴴ ⊗ₖ (1 : CMatrix X)) *ᵥ v) ≤ (k:ℝ) *
      ∑ m, weight (((1 : CMatrix Y) ⊗ₖ M m) *ᵥ v) := by
  refine (row_weight _ _).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun m _ => ?_) (Nat.cast_nonneg k))
  have he : ((1 : CMatrix (Fin k)) ⊗ₖ M m) * (Wᴴ ⊗ₖ (1 : CMatrix X)) =
      (Wᴴ ⊗ₖ (1 : CMatrix X)) * ((1 : CMatrix Y) ⊗ₖ M m) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,Matrix.mul_one,Matrix.one_mul]
  rw [Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec]
  exact (((iso_bound h).adjoint zero_le_one).tensor_right _).trans_eq (one_mul _)


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
