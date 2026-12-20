import Paper.Lower.Estimate.ScalarForm
import Paper.Lower.Flags.Signal

/-!
# Integrating the pointwise inequality of the two tests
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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mean_inequality {U V W Y : Ω → ℝ}
    (hU : Integrable U μ) (hV : Integrable V μ)
    (hW : Integrable W μ) (hY : Integrable Y μ) (A B C D E F : ℝ)
    (h : ∀ x, A * U x - B * (V x / 2) ≤
      C * (V x + W x) + D * W x + E + F * Y x) :
    A * (∫ x, U x ∂μ) - B * ((∫ x, V x ∂μ) / 2) ≤
      C * ((∫ x, V x ∂μ) + ∫ x, W x ∂μ) + D * (∫ x, W x ∂μ) +
        E + F * (∫ x, Y x ∂μ) := by
  have h₀ : Integrable (fun x => A * U x - B * (V x / 2)) μ :=
    (hU.const_mul _).sub ((hV.div_const _).const_mul _)
  have h₁ : Integrable (fun x => C * (V x + W x)) μ := (hV.add hW).const_mul _
  have h₂ : Integrable (fun x => C * (V x + W x) + D * W x) μ := h₁.add (hW.const_mul _)
  have h₃ : Integrable (fun x => C * (V x + W x) + D * W x + E) μ :=
    h₂.add (integrable_const _)
  have h₄ : Integrable (fun x => C * (V x + W x) + D * W x + E + F * Y x) μ :=
    h₃.add (hY.const_mul _)
  have he := integral_mono h₀ h₄ h
  rw [integral_sub (hU.const_mul A) ((hV.div_const 2).const_mul B), integral_const_mul,
    integral_const_mul,integral_div,integral_add h₃ (hY.const_mul F),
    integral_add h₂ (integrable_const E),integral_add h₁ (hW.const_mul D),
    integral_const_mul,integral_add hV hW,integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul] at he
  exact he

theorem collect {ε η τ U V W Y G D L M N X Z : ℝ}
    (he : 0 ≤ ε) (h₀ : 0 < η) (h₁ : η ≤ 1) (ht : 0 < τ)
    (hx : 0 ≤ X) (hz : 0 ≤ Z)
    (hu : L ≤ U) (hv : V ≤ 2*G) (hw : W ≤ 2*D) (hy : Y ≤ N)
    (h : (1-η)^2*U - (1-(1-η)^2 + 2*ε)*(V/2) ≤
      35*X*(V+W) + τ⁻¹*W + M + Z*Y) :
    (1-η)^2*L - (1-(1-η)^2 + 2*ε)*G ≤
      70*X*(G+D) + 2*τ⁻¹*D + M + Z*N := by
  have ha : 0 ≤ 1-(1-η)^2+2*ε := by
    nlinarith only [mul_nonneg h₀.le (sub_nonneg.mpr h₁),h₀,he]
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg (1-η))
  have h₃ := mul_le_mul_of_nonneg_left hv ha
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add hv hw) hx
  have h₅ := mul_le_mul_of_nonneg_left hw (inv_pos.mpr ht).le
  have h₆ := mul_le_mul_of_nonneg_left hy hz
  linarith only [h,h₂,h₃,h₄,h₅,h₆]

end

end QuantumSwitch.Paper.Lower.Estimate
