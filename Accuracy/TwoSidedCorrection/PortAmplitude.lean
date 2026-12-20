import Accuracy.TwoSidedCorrection.PortPolar
import Accuracy.TwoSidedCorrection.PortNormalization

/-!
# Amplitude control and positivity of both normalizations

The two norm estimates are on maps from the live input. In particular
the bound on the component outside the support is uniform over inputs.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Matrix Finset Auxiliary Tracial
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n : ℕ}
  {w z : YoungDiagram → ℝ} {δ : ℝ}

def cappedOp (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (w z : YoungDiagram → ℝ) :=
  functionOf T n w (fun p => cap (singular (Fintype.card T) w z p)) 1

def correctedOp (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (w z : YoungDiagram → ℝ) :=
  let b := beta (Fintype.card T) n w z
  functionOf T n w (deviation (Fintype.card T) w z b) (b⁻¹ * 1 - 1)

omit [Nonempty T] in
theorem corrected_eq :
    1 + correctedOp T n w z =
      ((beta (Fintype.card T) n w z : ℂ)⁻¹) • cappedOp T n w z := by
  unfold correctedOp functionOf deviation cappedOp
  dsimp only
  rw [extended_sub _ _ _ (fun _ => 1), extended_one, extended_scale, Complex.ofReal_inv]
  abel

theorem Chosen.beta_close (h : Chosen (Fintype.card T) n w z δ) (hδ : 0 < δ) :
    |beta (Fintype.card T) n w z - 1| ≤ 2 * δ := by
  let χ := state T (n+1) w
  let B := cappedOp T n w z
  have h₁ : ‖applyTo χ (1 : Matrix (T × Words (n+1) T) (T × Words (n+1) T) ℂ)‖ = 1 := by
    have ht := h.normalized
    have ha : (χ * χᴴ).trace = 1 := by rw [show χ = state T (n+1) w from rfl,
      state_norm h.family, ht, Complex.ofReal_one]
    rw [applyTo, Matrix.one_kronecker_one, Matrix.one_mul]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    apply norm_sq_of_gram
    rw [Program.embed_isometry χ ha]
    simp
  have hb : ‖applyTo χ B‖ = beta (Fintype.card T) n w z := by
    have hs := function_norm_sq h.family (B := T × Words (n+1) T) (F := 1) (by simp)
      (fun p => cap (singular (Fintype.card T) w z p)) 1
    rw [Matrix.one_mul] at hs
    apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ beta (Fintype.card T) n w z from Real.sqrt_nonneg _)).mp
    rw [beta_sq]
    exact hs
  have hm : ‖applyTo χ B - applyTo χ 1‖ ^ 2 ≤ 2 * δ ^ 2 := by
    rw [← applyTo_sub]
    have he : B - 1 = functionOf T n w
        (fun p => cap (singular (Fintype.card T) w z p) - 1) (1 - 1) := by
      rw [functionOf, extended_sub _ _ _ (fun _ => 1), extended_one]
      rfl
    rw [he]
    have hs := function_norm_sq h.family (B := T × Words (n+1) T) (F := 1) (by simp)
      (fun p => cap (singular (Fintype.card T) w z p) - 1) (1 - 1)
    rw [Matrix.one_mul] at hs
    exact hs.le.trans (h.capped_second Fintype.card_pos hδ)
  rw [← hb, ← h₁]
  exact (abs_norm_sub_norm_le _ _).trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (hm.trans (by nlinarith [sq_nonneg δ])))

theorem Chosen.capped_error (h : Chosen (Fintype.card T) n w z δ) (hδ : 0 < δ)
    {F : Matrix (Label n T) (T × Words (n+1) T) ℂ} (hf : Fᴴ * F = 1)
    (hp : F * functionOf T n w (singular (Fintype.card T) w z) 0 = sender T n w z) :
    ‖applyTo (state T (n+1) w) (F * cappedOp T n w z) - encoding (state T n z)‖ ≤
      2 * δ ^ 3 := by
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (applyTo (state T (n+1) w) (sender T n w z)) _).trans (add_le_add ?_ ?_)
  · rw [← applyTo_sub, ← hp, ← Matrix.mul_sub]
    have he : cappedOp T n w z - functionOf T n w (singular (Fintype.card T) w z) 0 =
        functionOf T n w (fun p => cap (singular (Fintype.card T) w z p) -
          singular (Fintype.card T) w z p) (1 - 0) := by
      rw [functionOf, functionOf, extended_sub]
      rfl
    rw [he]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [function_norm_sq h.family hf, ← pow_mul]
    exact h.truncate
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [missing_norm_sq h.family h.shorter, ← pow_mul]
  exact h.missing

theorem Chosen.capped_norm (h : Chosen (Fintype.card T) n w z δ)
    {F : Matrix (Label n T) (T × Words (n+1) T) ℂ} (hf : Fᴴ * F = 1) :
    ‖applyTo (state T (n+1) w) (F * cappedOp T n w z)‖ = beta (Fintype.card T) n w z := by
  apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ beta (Fintype.card T) n w z from Real.sqrt_nonneg _)).mp
  rw [beta_sq, cappedOp, function_norm_sq h.family hf]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
