import Paper.Lower.Flags.Circuit
import Paper.Lower.Coherent.Diagonal

/-!
# Replacing the measured amplitudes by their mixed derivatives
-/

namespace QuantumSwitch.Paper.Lower.Estimate

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {X I R : Type} [Fintype X] [Fintype I] [Fintype R]

def flatten (u : I → R → R → ℂ) (p : I × R × R) : ℂ := u p.1 p.2.1 p.2.2

theorem mass (u : I → R → R → ℂ) :
    weight (flatten u) = ∑ o, ∑ i, ∑ j, ‖u o i j‖^2 := by
  rw [weight,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem pair (u v : I → R → R → ℂ) :
    overlap (flatten v) (flatten u) = ∑ o, ∑ i, ∑ j, conj (v o i j) * u o i j := by
  rw [overlap,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

private theorem sub_weight (v w : X → ℂ) :
    weight w ≤ 2 * (weight v + weight (v - w)) := by
  have hl : v + -(v-w) = w := by abel
  have he : weight (-(v-w)) = weight (v-w) := by simp only [weight,Pi.neg_apply,norm_neg]
  simpa only [hl,he] using weight_add_le v (-(v-w))

theorem replace_amplitudes (u v x y : X → ℂ) {τ a b c d : ℝ} (hτ : 0 < τ)
    (ha : τ ≤ a) (h : ‖overlap y x‖ ≤ 8*a*(weight x + weight y) + b + c)
    (hd : weight u + weight v ≤ d) :
    2 * (overlap v u).re ≤
      35*a*(d + (weight (u-x) + weight (v-y))) +
      τ⁻¹ * (weight (u-x) + weight (v-y)) + 2*b + 2*c := by
  have ha' : 0 ≤ a := hτ.le.trans ha
  have hs : weight x + weight y ≤ 2 * (d + (weight (u-x) + weight (v-y))) := by
    linarith only [hd,sub_weight u x,sub_weight v y]
  have hh : (overlap v u).re =
      (overlap y x).re + (overlap (v-y) u).re + (overlap y (u-x)).re := by
    rw [overlap_sub_left,overlap_sub_right,Complex.sub_re,Complex.sub_re]
    ring
  have hu : (overlap (v-y) u).re ≤ τ/2 * weight u + τ⁻¹/2 * weight (v-y) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [overlap_flip u (v-y),RCLike.norm_conj]
    exact Coherent.young u (v-y) hτ
  have hv := (Complex.re_le_norm _).trans (Coherent.young y (u-x) hτ)
  have hb := (Complex.re_le_norm _).trans h
  have h₀ : weight u + weight y ≤ d + (weight x + weight y) := by
    linarith only [hd,weight_nonneg v,weight_nonneg x]
  have h₁ := mul_le_mul_of_nonneg_right ha
    (add_nonneg (weight_nonneg u) (weight_nonneg y))
  have h₂ := mul_le_mul_of_nonneg_left h₀ ha'
  have h₃ := mul_le_mul_of_nonneg_left hs ha'
  have h₄ := mul_nonneg ha' (add_nonneg (weight_nonneg (u-x)) (weight_nonneg (v-y)))
  linarith only [hh,hu,hv,hb,h₁,h₂,h₃,h₄]

end

end QuantumSwitch.Paper.Lower.Estimate
