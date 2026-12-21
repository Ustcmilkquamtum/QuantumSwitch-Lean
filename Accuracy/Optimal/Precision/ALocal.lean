import Accuracy.Optimal.Precision.UnitSquares
import Accuracy.Optimal.Precision.ManySquares
import Accuracy.Optimal.Precision.PanelPositive

/-!
# The two free A rows and the local Y Bell test

These estimates are pointwise and hold for every vector in the
complete output space, with no condition on the preceding history.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (u : S.Evidence C a → ℂ) (v : Pair k → S.Evidence C a → ℂ)

theorem atomA_free :
    (∑ l, ∑ m, weight (S.atomA C a c e s l m *ᵥ u)) ≤
      ‖fee K S.B‖^2 * (k:ℝ)^2 * weight u := by
  let P := S.piece C a true s e e 1 1 1
  have hp : Pᴴ = P := by simp only [P,piece_adj,Matrix.conjTranspose_one]
  have hp' : P * P = P := by simp only [P,piece_mul,Matrix.one_mul]
  have hg := testReal_bound hp hp' u
  simp only [atomA, transfer_full]
  simp only [Matrix.smul_mulVec,weight_scale,weight_form,← Finset.mul_sum,← testReal_sum]
  rw [transfer_fully]
  have he : (k:ℂ)^2 • P = (k:ℝ)^2 • P := by
    rw [show (k:ℂ)^2 = ((k:ℝ)^2 : ℝ) by simp]
    ext x y
    simp
  change ‖fee K S.B‖^2 * testReal ((k:ℂ)^2 • P) u ≤ _
  rw [he,testReal_scale,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

theorem rowA_free :
    (∑ l, weight (S.rowA C a c e s l *ᵥ u)) ≤
      ‖fee K S.B‖^2 * testReal (S.refA C a s) u := by
  let M := fun l m => S.transfer C a s c e l m (columnUnit m)
  let D := fun y z => S.piece C a true s e e 1 (columnUnit (y,z)) (columnUnit (y,z))
  have ht := price_fixed M D (S.transfer_ref_total C a c e s) u
  have he := weighted_rows (k:ℂ)⁻¹ (fee K S.B) M (fun _ => u)
  rw [ht,norm_inv,Complex.norm_natCast] at he
  simp only [rowA,Matrix.smul_mulVec,Matrix.sum_mulVec,transfer_full]
  simp only [Matrix.smul_mulVec] at he
  rw [he,rPanel_A]
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  calc
    _ = ‖fee K S.B‖^2 * testReal (S.grpREF C a true s e 1) u := by
      change _ = ‖fee K S.B‖^2 * testReal (∑ y, ∑ z, D y z) u
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (S.grpREF_le C a e s true u) (sq_nonneg _)

theorem atomA_row :
    (∑ l, weight ((k:ℂ)⁻¹ • ∑ m, S.atomA C a c e s l m *ᵥ v m)) ≤
      ‖fee K S.B‖^2/k * testPair (S.Aline C a 1 s) v := by
  let M := fun l m => S.transfer C a s c e l m 1
  let D := S.grpLine C a true s e 1
  have ht := price_diagonal M D (S.transfer_YY_total C a c e s) v
  have he := weighted_rows (k:ℂ)⁻¹ (fee K S.B) M v
  rw [ht,norm_inv,Complex.norm_natCast] at he
  simp only [atomA,transfer_full]
  rw [he,panel_A]
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  calc
    _ = ‖fee K S.B‖^2/k * testPair D v := by field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum (fun _ _ => S.grpLine_le C a e s true 1 _)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
