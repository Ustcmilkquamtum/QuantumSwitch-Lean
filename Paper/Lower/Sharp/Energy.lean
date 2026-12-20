import Paper.Lower.Sharp.Charge

/-! # Isolating the two mixed products before Haar integration -/

namespace QuantumSwitch.Paper.Lower.Sharp

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Estimate
noncomputable section

variable {X : Type} [Fintype X]

theorem opened_weight (v w : X → ℂ) :
    weight w ≤ 2 * (weight v + weight (v - w)) := by
  have hl : v + -(v-w) = w := by abel
  have he : weight (-(v-w)) = weight (v-w) := by simp only [weight,Pi.neg_apply,norm_neg]
  simpa only [hl,he] using weight_add_le v (-(v-w))

theorem pair_energy (u v x y : X → ℂ) (C : ℝ) {a b c d κ : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ κ)
    (h : ‖overlap y x‖ ≤ 8*a*(weight x + weight y) + b + c)
    (hd : weight u + weight v ≤ d) :
    2 * (overlap v u).re ≤
      35 * (a + κ) * (d + (weight (u-x) + weight (v-y))) +
      (weight (u-x) + weight (v-y)) + 2*b + 2*c + 2*κ*C +
      (charge κ C y (u-x) + charge κ C x (v-y)) := by
  have hs : weight x + weight y ≤ 2 * (d + (weight (u-x) + weight (v-y))) := by
    linarith only [hd,opened_weight u x,opened_weight v y]
  have hh : (overlap v u).re =
      (overlap y x).re + (overlap (v-y) (u-x)).re +
      (overlap y (u-x)).re + (overlap x (v-y)).re := by
    rw [overlap_flip (v-y) x,Complex.conj_re]
    simp only [overlap_sub_left,overlap_sub_right,Complex.sub_re]
    ring
  have hw := (Complex.re_le_norm _).trans (Coherent.young (v-y) (u-x) zero_lt_one)
  rw [inv_one] at hw
  have h₀ := (Complex.re_le_norm _).trans h
  have h₁ := mul_le_mul_of_nonneg_left hs ha
  have h₂ := mul_le_mul_of_nonneg_left hs hk
  have hn : 0 ≤ d + (weight (u-x) + weight (v-y)) :=
    add_nonneg ((add_nonneg (weight_nonneg _) (weight_nonneg _)).trans hd)
      (add_nonneg (weight_nonneg _) (weight_nonneg _))
  unfold charge
  linarith only [hh,hw,h₀,h₁,h₂,mul_nonneg ha hn,mul_nonneg hk hn]

end

end QuantumSwitch.Paper.Lower.Sharp
