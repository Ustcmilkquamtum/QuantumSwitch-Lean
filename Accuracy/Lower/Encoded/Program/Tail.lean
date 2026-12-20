import Accuracy.Lower.Encoded.Program.Marginal
import Paper.Lower.Environment.Rates

/-!
# Exponential loss from projecting both program inputs
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

open QuantumSwitch.Young QuantumSwitch.Paper.Lower.Environment

variable {k m j : ℕ} [NeZero k]

def rowProject (k m j : ℕ) : CMatrix (Programs k m) :=
  projector (rowCut (Fin k) m j) ⊗ₖ projector (rowCut (Fin k) m j)

omit [NeZero k] in
theorem rowProject_self : (rowProject k m j)ᴴ = rowProject k m j := by
  rw [rowProject,Matrix.conjTranspose_kronecker,projector_self (rowCut_adjoint (Fin k) m j)]

omit [NeZero k] in
theorem rowProject_square : rowProject k m j * rowProject k m j = rowProject k m j := by
  rw [rowProject,← Matrix.mul_kronecker_mul,projector_square (rowCut_square (Fin k) m j)]

theorem list_loss (h : Wide 1 m k (j+1)) (A : Channel (Fin k) (Fin k)) :
    ‖1 - ((Words.productState (Port.choiState A) m).matrix *
      projector (rowCut (Fin k) m j)).trace‖ ≤ (1/2 : ℝ)^(j+1) := by
  rw [list_bad,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,Fintype.card_fin]
  have hk₀ := NeZero.pos k
  have ht := row_trace (Fin k) m j
  simp only [Fintype.card_fin] at ht
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  by_cases hm : j+1 ≤ m
  · refine le_trans (le_of_eq ?_)
      (row_rate zero_le_one (NeZero.pos k) (Nat.succ_pos _) h)
    rw [pow_sub₀ _ (by positivity) hm,inv_pow,one_div,inv_pow]
    have hk : (k:ℝ) ≠ 0 := by positivity
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm),Nat.cast_zero,zero_mul,zero_mul,mul_zero]
    positivity

theorem pair_loss (h : Wide 1 m k (j+1)) (hj : 2*k ≤ j+1)
    (A B : Channel (Fin k) (Fin k)) :
    ((pairChoi m A B).matrix * (1 - rowProject k m j)).trace.re ≤
      (2*(1/2:ℝ)^k)^2 := by
  let S := fun X : Channel (Fin k) (Fin k) => Words.productState (Port.choiState X) m
  let P := projector (rowCut (Fin k) m j)
  let z := fun X => ((S X).matrix * P).trace
  let e := (1/2:ℝ)^(j+1)
  have hv (X) : ‖1 - z X‖ ≤ e := list_loss h X
  have hz : ‖z A‖ ≤ 2 := by
    have hw := (norm_sub_le (1 : ℂ) (1 - z A)).trans
      (add_le_add (le_refl _) ((hv A).trans (pow_le_one₀ (by norm_num) (by norm_num))))
    rw [sub_sub_cancel,norm_one] at hw
    exact hw.trans_eq (by norm_num)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,QIT.State.trace_eq_one]
  change (1 - (((S A).matrix ⊗ₖ (S B).matrix) * (P ⊗ₖ P)).trace).re ≤ _
  rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
  change (1 - z A * z B).re ≤ _
  rw [show 1 - z A * z B = 1 - z A + z A * (1 - z B) by ring]
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul]
  have he : e ≤ ((1/2:ℝ)^k)^2 := by
    rw [← pow_mul,mul_comm k]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  refine (add_le_add (hv A) (mul_le_mul hz (hv B) (norm_nonneg _) (by norm_num))).trans ?_
  rw [mul_pow]
  linarith only [he,sq_nonneg ((1/2:ℝ)^k)]

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
