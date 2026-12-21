import Accuracy.Optimal.Precision.Core
import Accuracy.Optimal.Precision.Instrument
import Accuracy.Optimal.Precision.Pull
import Accuracy.Optimal.Shared.DirectionTail
import Accuracy.Optimal.Moments.Energy

/-! # Testing a pair with one fresh coordinate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

theorem sum_squares {z : Fin k → ℂ} {b : ℝ}
    (h : ∀ w : Fin k → ℂ, weight w = 1 → ‖∑ i, w i * z i‖ ≤ b) :
    ∑ i, ‖z i‖^2 ≤ b^2 := by
  by_cases hz : z = 0
  · simp [hz,sq_nonneg]
  have hp := lt_of_le_of_ne (lengthSq_nonneg z) (Ne.symm (mt (lengthSq_eq_zero z).mp hz))
  let a : ℂ := ((Real.sqrt (lengthSq z))⁻¹ : ℝ)
  have ha : ‖a‖^2 = (lengthSq z)⁻¹ := by
    unfold a
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,Real.sq_sqrt hp.le]
  have hw : weight (a • star z) = 1 := by
    change lengthSq (a • star z) = _
    rw [lengthSq_smul,star_length,ha,inv_mul_cancel₀ hp.ne']
  have ht := pow_le_pow_left₀ (norm_nonneg _) (h _ hw) 2
  change ‖(a • star z) ⬝ᵥ z‖ ^2 ≤ _ at ht
  rw [smul_dotProduct,← lengthSq_inner,smul_eq_mul,norm_mul,mul_pow,ha,
    Complex.norm_real,Real.norm_of_nonneg hp.le,inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hp.ne'] at ht
  exact ht

def foldPair (r : Bit) (A : CMatrix (Pair k)) : CMatrix (Fin k) :=
  (k:ℝ)⁻¹ • ∑ i, A.submatrix (fun x => xy r x i) (fun x => xy r x i)

theorem fold_entry (r : Bit) (A : CMatrix (Pair k)) (x y : Fin k) :
    foldPair r A x y = (k:ℂ)⁻¹ * ∑ i, A (xy r x i) (xy r y i) := by
  simp [foldPair,Complex.real_smul,Matrix.sum_apply]

theorem fold_mono (r : Bit) {A B : CMatrix (Pair k)} (h : A ≤ B) :
    foldPair r A ≤ foldPair r B := by
  exact smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    (Matrix.le_iff.mp h).submatrix (fun x => xy r x i)) (by positivity)

theorem fold_nonneg (r : Bit) {A : CMatrix (Pair k)} (h : 0 ≤ A) :
    0 ≤ foldPair r A := by
  rw [← show foldPair r (0 : CMatrix (Pair k)) = 0 by ext; simp [fold_entry]]
  exact fold_mono _ h

theorem fold_add (r : Bit) (A B : CMatrix (Pair k)) :
    foldPair r (A+B) = foldPair r A + foldPair r B := by
  ext
  simp [fold_entry,Finset.sum_add_distrib,mul_add]

theorem fold_scale (r : Bit) (A : CMatrix (Pair k)) (s : ℝ) :
    foldPair r (s • A) = s • foldPair r A := by
  ext
  simp [fold_entry,Complex.real_smul,← Finset.mul_sum,mul_left_comm]

def insert (r : Bit) (i : Fin k) : Matrix (Pair k) (Fin k) ℂ :=
  Matrix.of fun p x => if p = xy r x i then 1 else 0

theorem insert_back (r : Bit) (i : Fin k) (A : CMatrix (Pair k)) :
    Iso.back (insert r i) A = A.submatrix (fun x => xy r x i) (fun x => xy r x i) := by
  ext
  simp [Iso.back,insert,Matrix.mul_apply]

theorem insert_sum (r : Bit) (w v : Fin k → ℂ) :
    (∑ i, w i • (insert r i *ᵥ v)) = if r = 0 then pairVector w v else pairVector v w := by
  ext ⟨x,y⟩
  by_cases h : r = 0 <;> simp [insert,Matrix.mulVec,dotProduct,xy,h,pairVector,
    ite_and,mul_comm]


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
