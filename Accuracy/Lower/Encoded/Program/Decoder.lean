import Accuracy.Lower.Encoded.Program.Bounds
import Accuracy.Lower.Encoded.Program.Constants
import Accuracy.Lower.Encoded.Program.DecoderBound

/-!
# Uniform two-list decoder for the conditional switch
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

open _root_.QuantumSwitch.Accuracy.Lower.Rare.Encoded.Ports

set_option synthInstance.maxSize 4096

theorem decoder (α : ℝ) (ha : 0 < α) :
    ∃ (C c t : ℝ), 0 < C ∧ 0 < c ∧ 0 < t ∧
    ∀ (k : ℕ) [NeZero k] (τ : Probability), τ.p ≤ t →
      ∃ read : Channel (View k × Programs k ⌈α*(k:ℝ)^2⌉₊) (View k),
      ∀ A B : Channel (Fin k) (Fin k),
        CompleteBound (Program.decode read (pairChoi ⌈α*(k:ℝ)^2⌉₊ A B))
          (target τ A B) (C * (τ.p^2 + Real.exp (-c*(k:ℝ)))) := by
  have hb := budget_pos ha
  refine ⟨budget α ^ 2 + 24576,1/4,(budget α)⁻¹,by positivity,by norm_num,by positivity,?_⟩
  intro k _ τ ht
  let m := ⌈α*(k:ℝ)^2⌉₊
  let j := Ports.scale α*k
  have hk := NeZero.pos k
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hj : 2*k ≤ j := Nat.mul_le_mul_right _ (scale_large ha)
  have hp : 0 < j := by omega
  have ha₀ : 0 ≤ τ.p * budget α := mul_nonneg τ.nonneg hb.le
  have ha₁ : τ.p * budget α ≤ 1 := by
    rw [← one_div,le_div_iff₀ hb] at ht
    exact ht
  have hf := (attempt_cut (k := k) (m := m) hp τ).mono
    (mul_le_mul_of_nonneg_left (scale_budget ha k) τ.nonneg)
  refine ⟨completeRead _ (hf.mono ha₁),?_⟩
  intro A B
  have hw : 1 ≤ (k:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hk)
  refine (decoder_bound τ (attempt k m τ) (rowProject k m j) ha₀ ha₁ hw (attempt_size hm τ)
    rowProject_self rowProject_square hf A B _ (attempt_exact hm A B τ)
    (by positivity) (pair_loss (scale_wide ha k) (Nat.le_succ_of_le hj) A B)).mono ?_
  rw [mul_pow]
  have h₀ : 0 ≤ (budget α)^2 * Real.exp (-(1/4:ℝ)*(k:ℝ)) := by positivity
  linarith only [exponential k,h₀,sq_nonneg τ.p]

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
