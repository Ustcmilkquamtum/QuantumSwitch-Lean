import Accuracy.TwoSidedCorrection.ChoiLeakage
import Accuracy.TwoSidedCorrection.EdgeEstimates

/-!
# Norm of the coherent average on a chosen subspace

This transports a bound for the Bell Gram operator to the physical
program registers. All input, output and spectator dimensions are kept
explicit, including the environments of the early calls.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset Young.Bell Auxiliary
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {n : ℕ} {α β σ : Type} [Fintype α] [Fintype β] [Fintype σ]
  [DecidableEq α] [DecidableEq β] [DecidableEq σ] [Nonempty α]

theorem cutoff_norm (M : Matrix (Words n α) (Words n α) ℂ) (hm : Mᴴ = M) :
    let P := (1 : Matrix α α ℂ) ⊗ₖ M
    ‖C n α β σ * liftCut β σ M‖ ^ 2 ≤
      (n : ℝ)⁻¹ * (Fintype.card α : ℝ) ^ 2 * ‖P * Γ α n * P‖ := by
  intro P
  let e := separate n α β σ
  let Iw := (1 : Matrix (σ × Words n β) (σ × Words n β) ℂ)
  have h : (C n α β σ * liftCut β σ M)ᴴ * (C n α β σ * liftCut β σ M) =
      ((n : ℂ)⁻¹ * (Fintype.card α : ℂ) ^ 2) •
        (((P * Γ α n * P) ⊗ₖ Iw).submatrix e e) := by
    rw [conjTranspose_mul, liftCut_adj, hm, Matrix.mul_assoc, ← Matrix.mul_assoc (C n α β σ)ᴴ,
      C_gram, Matrix.smul_mul, Matrix.mul_smul]
    simp only [liftCut, P, Iw, e, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_assoc]
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, h, norm_smul, Complex.norm_mul, norm_inv,
    norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_submatrix_le _ e.injective e.injective).trans
    (tensor_right_norm _)) (by positivity)

theorem uniform_cutoff_norm (d L : ℕ) (hd : 0 < d) (hL : 0 < L)
    (hα : Fintype.card α = d) (hn : n = d ^ 2 * L)
    (M : Matrix (Words n α) (Words n α) ℂ) (hm : Mᴴ = M)
    (hΓ : let P := (1 : Matrix α α ℂ) ⊗ₖ M
          ‖P * Γ α n * P‖ ≤ 1 + ((32 * (d : ℝ) * L - 1) / d)) :
    ‖C n α β σ * liftCut β σ M‖ ^ 2 ≤ 33 := by
  refine (cutoff_norm M hm).trans ?_
  refine (mul_le_mul_of_nonneg_left hΓ (by positivity)).trans ?_
  rw [hα, hn]
  push_cast
  have h₀ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  field_simp
  nlinarith

theorem crude_norm (hn : 0 < n) (hΓ : ‖Γ α n‖ ≤ (n : ℝ)) :
    ‖C n α β σ‖ ^ 2 ≤ (Fintype.card α : ℝ) ^ 2 := by
  have h := cutoff_norm (β := β) (σ := σ) (1 : Matrix (Words n α) (Words n α) ℂ)
    Matrix.conjTranspose_one
  simp only [liftCut, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, Matrix.mul_one,
    Matrix.one_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hΓ (by positivity)).trans (le_of_eq (by field_simp)))

theorem raw_bound (hn : 0 < n) (hΓ : ‖Γ α n‖ ≤ (n : ℝ))
    (H : Matrix (β × σ) (β × σ) ℂ) (hh : ‖H‖ ≤ 4) :
    ‖raw (Fin n) α H‖ ≤ 4 * (Fintype.card α : ℝ) ^ 2 := by
  have hu := crude_norm (β := β) (σ := σ) hn hΓ
  rw [← C_compression]
  refine (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right
    (l2_opNorm_mul _ _) (norm_nonneg _)).trans ?_)
  rw [l2_opNorm_conjTranspose]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((tensor_one_norm H).trans hh) (norm_nonneg _)) (norm_nonneg _)).trans ?_
  nlinarith

end

end QuantumSwitch.Accuracy.TwoSided.Program
