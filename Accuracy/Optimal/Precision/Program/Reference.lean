import Accuracy.Optimal.Precision.Program.Bell

/-! # Price of extracting one group from the unnormalised Bell test -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

def refereeBell (k : ℕ) : CMatrix (Face k) :=
  ∑ y, ∑ z, columnUnit (y,z) ⊗ₖ EX 1 y z

theorem referee_plain (k : ℕ) : refereeBell k = ∑ g, plain k g g 1 := by
  simp only [refereeBell,plain,Fintype.sum_prod_type (α₁ := Fin k) (α₂ := Fin k)]
  rw [Finset.sum_comm (f := fun g y => ∑ z,
    columnUnit (y,z) ⊗ₖ expose (move g g
      ((1 : CMatrix (Fin k)) ⊗ₖ columnUnit (y,z))))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  ext ⟨i,l⟩ ⟨j,m⟩
  cases l <;> cases m <;> simp [Matrix.sum_apply,EX,expose,groups,move,ite_and,
    mul_ite,eq_comm]

theorem reference_value [NeZero k] (v : Face k → ℂ) :
    testReal (refereeBell k) v = (k:ℝ) * ∑ g, weight ((insert k g)ᴴ *ᵥ v) := by
  have he (g : Bit) : plain k g g 1 = (k:ℝ) • (insert k g * (insert k g)ᴴ) := by
    have h := insert_plain g g (1 : CMatrix (Fin k))
    rw [Matrix.mul_one] at h
    rw [← h,show ((k:ℝ) • ((k:ℂ)⁻¹ • plain k g g 1)) =
      (k:ℂ) • ((k:ℂ)⁻¹ • plain k g g 1) by ext i j; simp [Complex.real_smul]]
    rw [smul_inv_smul₀ (by exact_mod_cast NeZero.ne k)]
  rw [referee_plain,testReal_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by
    rw [he,testReal_scale,weight_form,Matrix.conjTranspose_conjTranspose]

theorem reference_le [NeZero k] (g : Bit) (v : Face k → ℂ) :
    (k:ℝ) * weight ((insert k g)ᴴ *ᵥ v) ≤ testReal (refereeBell k) v := by
  rw [reference_value]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Finset.single_le_sum (f := fun h => weight ((insert k h)ᴴ *ᵥ v))
    (fun _ _ => weight_nonneg _) (Finset.mem_univ g)


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
