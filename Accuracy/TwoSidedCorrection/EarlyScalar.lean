import Accuracy.TwoSidedCorrection.CutoffTail

/-!
# Uniformity of the early estimates

The coefficient 80 below accounts for both exterior projections and for
the part of the interior cost proportional to the rejected weight. The
other part of the cost is supplied by the variance.
-/

namespace QuantumSwitch.Accuracy.TwoSided

noncomputable section

theorem cutoff_trace_tail {n d L : ℕ} (hd : 0 < d) (hL : 0 < L) (hn : n = earlyCount d L)
    {x w : ℝ} (hx : x ^ 2 ≤ w / (d : ℝ) ^ n)
    (hw : let ℓ := rowLimit d L + 1
          w ≤ (n.choose ℓ : ℝ) * ((d + ℓ - 1).choose ℓ : ℝ) * (d : ℝ) ^ (n - ℓ)) :
    (d : ℝ) ^ 4 * x ≤ (L : ℝ)⁻¹ ^ 4 := by
  let ℓ := rowLimit d L + 1
  refine cutoff_power d L hd hL (hx.trans ?_)
  have htail := cutoff_tail d L hd hL
  rw [← hn] at htail
  refine le_trans ?_ htail
  refine (div_le_div_of_nonneg_right hw (by positivity)).trans ?_
  by_cases h : ℓ ≤ n
  · have hpow : (d : ℝ) ^ n = (d : ℝ) ^ (n - ℓ) * d ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [hpow]
    exact le_of_eq (by unfold ℓ; field_simp)
  · have hz := Nat.choose_eq_zero_of_lt (lt_of_not_ge h)
    simp only [show rowLimit d L + 1 = ℓ by rfl, hz, Nat.cast_zero, zero_mul, zero_div, le_refl]

theorem cutoff_bias_scalar {a d ε t : ℝ} (hd : 1 ≤ d) (he : 0 ≤ ε)
    (hε : d ^ 4 * ε ≤ t ^ 4) (ha : a ≤ 4 * d ^ 2) :
    2 * a * ε ≤ 8 * t ^ 4 := by
  have h₂ : d ^ 2 ≤ d ^ 4 := pow_le_pow_right₀ hd (by decide)
  nlinarith [mul_le_mul_of_nonneg_right ha he, mul_le_mul_of_nonneg_right h₂ he]

theorem cutoff_gram_scalar {a p v d ε h t : ℝ} (hd : 1 ≤ d) (he : 0 ≤ ε)
    (ha₀ : 0 ≤ a) (hp₀ : 0 ≤ p) (ht : t ≤ 1) (ht₀ : 0 ≤ t)
    (hε : d ^ 4 * ε ≤ t ^ 4) (ha : a ≤ 4 * d ^ 2) (hp : p ≤ 4)
    (hv : v ≤ 2 * h * t) :
    (4 * a + 2 * a ^ 2) * ε + 2 * (ε * p) ^ 2 + 3 * v ≤ 80 * t ^ 4 + 6 * h * t := by
  have h₁ : ε ≤ t ^ 4 :=
    (le_mul_of_one_le_left he (one_le_pow₀ hd)).trans hε
  have h₂ : ε ≤ 1 := h₁.trans (pow_le_one₀ ht₀ ht)
  have h₃ : 4 * a * ε ≤ 16 * t ^ 4 := by
    linarith only [cutoff_bias_scalar hd he hε ha]
  have h₄ : a ^ 2 * ε ≤ 16 * t ^ 4 := by
    have h₅ : a ^ 2 ≤ 16 * d ^ 4 := (pow_le_pow_left₀ ha₀ ha 2).trans (le_of_eq (by ring))
    nlinarith only [mul_le_mul_of_nonneg_right h₅ he, hε]
  have h₅ : (ε * p) ^ 2 ≤ 16 * t ^ 4 := by
    rw [mul_pow]
    refine (mul_le_mul (show ε ^ 2 ≤ t ^ 4 from (by nlinarith only [he, h₁,h₂]))
      (show p ^ 2 ≤ 16 by nlinarith) (sq_nonneg _) (by positivity)).trans (le_of_eq (mul_comm _ _))
  linarith only [h₃,h₄,h₅,hv]

end

end QuantumSwitch.Accuracy.TwoSided
