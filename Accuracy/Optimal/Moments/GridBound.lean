import Accuracy.Optimal.Moments.Premium
import Accuracy.Optimal.Moments.Grid

/-!
# The matrix part of the normalized-letter estimate

The entire square matrix of generators is compressed at once. In
particular the estimate has no loss proportional to the number of
columns, even when the scalar index is entangled with the memory.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Shared Gaussian Lower Lower.Frame
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {k : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ t B : ℝ}
  {R : WordAct (Data k) X} {F : Sample k → CMatrix X}

theorem den_symm (ℓ : ℝ) (a b : Bit) : den ℓ a b = den ℓ b a := by simp [den,eq_comm]

theorem Law.compressed (h : Law R F) (hl : 1 ≤ ℓ) (a b : Bit) (r : Bool)
    (v : Fin k × X → ℂ) (ht : 0 ≤ t) (hv : weight v ≤ B)
    (he : ∀ G : CMatrix (Data k), Tested ℓ G →
      energy ((R.left (Fin k)).act G⁻¹) v ≤ B) :
    weight ((border k a b • (1 : CMatrix (Fin k × X)) + R.grid a b r) *ᵥ v) ≤
      (8*den ℓ a b)^2 * (2*t^2 * weight v + 8*Real.exp (-t)*(overhead k * B)) := by
  obtain ⟨p⟩ := Panel.exists_panel k (show 0 < ℓ by linarith)
  have ho (x : Sample k) : ‖outcome a b r x‖^2 ≤
      (8*den ℓ a b)^2 * (2*t^2+8*Real.exp (-t)*p.fee x) := by
    rw [den_symm ℓ a b]
    exact (pow_le_pow_left₀ (norm_nonneg _) (outcome_norm a b r x) 2).trans
      (p.square_bound x b a ht)
  refine (compress h.pos h.total (h.grid a b r) (h.weighted p hl _ _ _) ho v).trans ?_
  rw [Matrix.kronecker_smul,Matrix.kronecker_add,Matrix.kronecker_smul,
    Matrix.one_kronecker_one,Matrix.kronecker_smul,premium_left,energy_scalar,energy_add,
    energy_scalar,energy_one,energy_scalar]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (premium_bound p hl hv he) (by positivity)) _) (sq_nonneg _)

theorem Law.grid_bound (h : Law R F) (hl : 1 ≤ ℓ) (a b : Bit) (r : Bool)
    (v : Fin k × X → ℂ) (ht : (k:ℝ) ≤ t) (hv : weight v ≤ B)
    (he : ∀ G : CMatrix (Data k), Tested ℓ G →
      energy ((R.left (Fin k)).act G⁻¹) v ≤ B) :
    weight (R.grid a b r *ᵥ v) ≤
      (den ℓ a b)^2 * (264*t^2 * weight v + 1024*Real.exp (-t)*(overhead k * B)) := by
  let A := border k a b • (1 : CMatrix (Fin k × X)) + R.grid a b r
  have ht' := (Nat.cast_nonneg k).trans ht
  have ha := h.compressed hl a b r v ht' hv he
  have hh : R.grid a b r *ᵥ v = A *ᵥ v + (-border k a b) • v := by
    simp only [A,Matrix.add_mulVec,Matrix.smul_mulVec,one_mulVec,neg_smul]
    abel
  rw [hh]
  refine (weight_add_le _ _).trans ?_
  rw [weight_scale,norm_neg]
  have hc : ‖border k a b‖ ≤ 2*t*den ℓ a b :=
    (border_norm k a b).trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) (den_ge hl a b)))
  exact (mul_le_mul_of_nonneg_left (add_le_add ha (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hc 2) (weight_nonneg v))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end QuantumSwitch.Accuracy.Optimal.Moments
