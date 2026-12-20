import Accuracy.Lower.Frame.FrameBridge

/-! # Equivalent real-power form of the frame estimate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

def PowerResult : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 →
    ∀ {M N : ℕ} (C : SwitchCircuit (.dim d) M N), C.Simulates ε →
      c * max ((d : ℝ)^2) ((d : ℝ)^(4/3 : ℝ) * ε^(-1/3 : ℝ)) ≤ ((M+N : ℕ) : ℝ)

theorem cubic_to_power {d q ε c : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (hε : 0 < ε) (h₁ : c * d^2 ≤ q) (h₂ : c * d^4 ≤ q^3 * ε) :
    min 1 c * max (d^2) (d^(4/3 : ℝ) * ε^(-1/3 : ℝ)) ≤ q := by
  let a := min 1 c
  have ha : 0 < a := lt_min (by norm_num) hc
  have ha₁ : a ≤ 1 := min_le_left _ _
  have ha₂ : a ≤ c := min_le_right _ _
  have ha₃ : a^3 ≤ c := (pow_le_of_le_one ha.le ha₁ (by decide : (3:ℕ) ≠ 0)).trans ha₂
  rw [mul_max_of_nonneg _ _ ha.le]
  refine max_le ((mul_le_mul_of_nonneg_right ha₂ (sq_nonneg _)).trans h₁) ?_
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) hq
  rw [mul_pow,mul_pow, ← Real.rpow_mul_natCast hd,← Real.rpow_mul_natCast hε.le,
    show (4/3 : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(4 : ℕ) by norm_num,
    show (-1/3 : ℝ) * (↑(3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_natCast, Real.rpow_neg hε.le,
    Real.rpow_one, ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_iff₀ hε).mpr ((mul_le_mul_of_nonneg_right ha₃ (by positivity)).trans h₂)

theorem CubicResult.power (h : CubicResult) : PowerResult := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨min 1 c,lt_min (by norm_num) hc,?_⟩
  intro d hd ε hε he M N C hs
  obtain ⟨h₁,h₂⟩ := h d hd ε hε he C hs
  exact cubic_to_power hc (by positivity) (by positivity) hε h₁ h₂

end QuantumSwitch.Accuracy.Lower.Frame
