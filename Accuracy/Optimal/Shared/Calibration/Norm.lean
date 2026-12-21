import Accuracy.Optimal.Shared.CalibrationSpec
import QuantumSwitch.Gaussian.RadialLoss
import QuantumSwitch.Gaussian.MeanPower

/-! # Hilbert--Schmidt estimates in the calibration argument -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian

variable {T X D : Type} [Fintype T] [Fintype D] [Fintype X]

def pack : Matrix T D ℂ ≃ₗ[ℝ] Vec (T × D) where
  toFun A := WithLp.toLp 2 (entries A)
  invFun x := array x.ofLp
  left_inv A := array_entries A
  right_inv x := by simp only [entries_array,WithLp.toLp_ofLp]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hs (A : Matrix T D ℂ) : ℝ := ‖pack A‖

theorem hs_nonneg (A : Matrix T D ℂ) : 0 ≤ hs A := norm_nonneg _

theorem hs_sq (A : Matrix T D ℂ) : hs A ^ 2 = lengthSq (entries A) :=
  (lengthSq_norm _).symm

theorem hs_sub (A B : Matrix T D ℂ) : hs (A-B) = dist (pack A) (pack B) := by
  rw [dist_eq_norm,hs,map_sub]

theorem hs_triangle (A B : Matrix T D ℂ) : hs (A+B) ≤ hs A + hs B := by
  rw [hs,map_add]
  exact norm_add_le _ _

theorem hs_adjoint (A : Matrix T D ℂ) : hs Aᴴ = hs A := by
  rw [← sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _),hs_sq,hs_sq]
  simp only [lengthSq,Fintype.sum_prod_type,entries,conjTranspose_apply,norm_star]
  exact Finset.sum_comm

theorem hs_smul (r : ℝ) (A : Matrix T D ℂ) : hs (r • A) = |r| * hs A := by
  rw [hs,map_smul,norm_smul,Real.norm_eq_abs,hs]

theorem hs_one [DecidableEq T] : hs (1 : CMatrix T) ^ 2 = Fintype.card T := by
  rw [hs_sq]
  apply Complex.ofReal_injective
  rw [lengthSq_entries,conjTranspose_one,Matrix.one_mul,Matrix.trace_one,Complex.ofReal_natCast]

theorem op_le_hs [DecidableEq D] (A : Matrix T D ℂ) : ‖A‖ ≤ hs A := by
  rw [← sq_le_sq₀ (norm_nonneg _) (hs_nonneg _),hs_sq]
  exact op_sq_le _

theorem hs_mul_left [DecidableEq D] (A : Matrix T D ℂ) (B : Matrix D X ℂ) :
    hs (A*B) ≤ ‖A‖ * hs B := by
  rw [← sq_le_sq₀ (hs_nonneg _) (mul_nonneg (norm_nonneg _) (hs_nonneg _)),mul_pow,
    ← hs_adjoint,← hs_adjoint B,hs_sq,hs_sq,conjTranspose_mul,lengthSq_rows,lengthSq_rows,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : (Bᴴ * Aᴴ) i = star (A *ᵥ (star (Bᴴ i))) := by
    funext j
    simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm]
  rw [he,star_length]
  exact (lengthSq_mv _ _).trans_eq (by rw [star_length])

theorem hs_mul_right [DecidableEq D] [DecidableEq X] (A : Matrix T D ℂ) (B : Matrix D X ℂ) :
    hs (A*B) ≤ hs A * ‖B‖ := by
  rw [← hs_adjoint,conjTranspose_mul]
  exact (hs_mul_left _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose,hs_adjoint,mul_comm])

theorem hs_sum {I : Type} (s : Finset I) (A : I → Matrix T D ℂ) :
    hs (∑ i ∈ s, A i) ≤ ∑ i ∈ s, hs (A i) := by
  rw [hs,map_sum]
  exact norm_sum_le _ _

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
