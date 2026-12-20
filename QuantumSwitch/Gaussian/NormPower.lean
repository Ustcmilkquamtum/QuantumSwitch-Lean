import QuantumSwitch.Gaussian.SquareMean

/-! # Even trace moments and the operator norm -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K J : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype J]

theorem hermitian_power {H : Matrix K K ℂ} (hh : Hᴴ = H) (p : ℕ) : ‖H^p‖ = ‖H‖^p := by
  have he : IsSelfAdjoint H := hh
  refine le_antisymm (norm_pow_le _ _) ?_
  by_cases h : H = 0
  · simp [h]
    cases p <;> simp
  have h₀ : 0 < ‖H‖ := norm_pos_iff.mpr h
  apply le_of_mul_le_mul_right _ (pow_pos h₀ (2^p-p))
  calc
    _ = ‖H^(2^p)‖ := by rw [← pow_add,Nat.add_sub_of_le p.lt_two_pow_self.le,he.norm_pow_two_pow]
    _ = ‖H^p * H^(2^p-p)‖ := by rw [← pow_add,Nat.add_sub_of_le p.lt_two_pow_self.le]
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_pow_le _ _) (norm_nonneg _))

omit [Nonempty K] in
theorem trace_square (H : Matrix K K ℂ) (hh : Hᴴ = H) (p : ℕ) :
    (H^(2*p)).trace.re = lengthSq (entries (H^p)) := by
  have h := lengthSq_entries (H^p)
  rw [conjTranspose_pow,hh,← pow_add,← two_mul] at h
  rw [← h,Complex.ofReal_re]

theorem trace_dominates {H : Matrix K K ℂ} (hh : Hᴴ = H) (p : ℕ) :
    ‖H‖^(2*p) ≤ (H^(2*p)).trace.re := by
  rw [trace_square H hh,Nat.mul_comm,pow_mul,← hermitian_power hh]
  exact op_sq_le _

theorem trace_upper {H : Matrix K K ℂ} (hh : Hᴴ = H) (p : ℕ) :
    (H^(2*p)).trace.re ≤ Fintype.card K * ‖H‖^(2*p) := by
  rw [trace_square H hh,Nat.mul_comm,pow_mul,← hermitian_power hh]
  exact op_sq_upper _

omit [Fintype K] [DecidableEq K] [Nonempty K] in
theorem gram_star (A : Matrix J K ℂ) : (Aᴴ * A)ᴴ = Aᴴ * A := by simp

omit [Nonempty K] in
theorem gram_norm (A : Matrix J K ℂ) : ‖Aᴴ * A‖ = ‖A‖^2 := by
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,sq]

theorem gram_trace_le (A : Matrix J K ℂ) (p : ℕ) :
    ((Aᴴ * A)^(2*p)).trace.re ≤ Fintype.card K * ‖A‖^(2*(2*p)) := by
  rw [pow_mul ‖A‖,← gram_norm]
  exact trace_upper (gram_star A) p

theorem gram_trace_ge (A : Matrix J K ℂ) (p : ℕ) :
    ‖A‖^(2*(2*p)) ≤ ((Aᴴ * A)^(2*p)).trace.re := by
  rw [pow_mul ‖A‖,← gram_norm]
  exact trace_dominates (gram_star A) p

end QuantumSwitch.Gaussian
