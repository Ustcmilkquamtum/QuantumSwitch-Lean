import QuantumSwitch.Haar.Calculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Matrix-unit derivatives on the unitary group and Haar integration by parts

The real curves defining the two derivatives act by right translation.
The integral is a bounded real-linear map in the sup norm. Hence the
derivative of the integral is the integral of the derivative. Right
invariance makes this zero.
-/

open QIT Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
variable {i j : E} {p : Bool} {f d a g e b : Frame E → ℂ}

theorem integrable (hf : Continuous f) : Integrable f unitaryHaarMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def avg : C(Frame E, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun F => ∫ V, F V ∂unitaryHaarMeasure
      map_add' := by
        intro F G
        exact integral_add (integrable F.continuous) (integrable G.continuous)
      map_smul' := by
        intro t F
        exact integral_smul t F } 1 (by
    intro F
    change ‖∫ V, F V ∂unitaryHaarMeasure‖ ≤ 1 * ‖F‖
    simpa using norm_integral_le_of_norm_le_const
      (μ := unitaryHaarMeasure) (f := fun V => F V)
      (Filter.Eventually.of_forall F.norm_coe_le_norm))

theorem right_invariant (f : Frame E → ℂ) (W : Frame E) :
    (∫ V, f (V * W) ∂unitaryHaarMeasure) = ∫ V, f V ∂unitaryHaarMeasure := by
  have h : Measure.IsHaarMeasure (unitaryHaarMeasure (a := E)) := by
    unfold unitaryHaarMeasure
    infer_instance
  let _ : Measure.IsMulRightInvariant (unitaryHaarMeasure (a := E)) :=
    ⟨fun _ => Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  exact integral_mul_right_eq_self (μ := unitaryHaarMeasure) f W

theorem Along.integral_zero (h : Along i j p f d) :
    ∫ V, d V ∂unitaryHaarMeasure = 0 := by
  obtain ⟨F,D,hF,hD,hf⟩ := h
  have hc : avg ∘ F = fun _ => ∫ V, f V ∂unitaryHaarMeasure := by
    funext t
    change (∫ V, F t V ∂unitaryHaarMeasure) = _
    simp_rw [hF]
    exact right_invariant f _
  have hd := avg.hasFDerivAt.comp_hasDerivAt _ hf
  rw [hc] at hd
  rw [← funext hD]
  exact hd.unique (hasDerivAt_const _ _)

namespace HasD

omit [Nonempty E] in
private theorem continuous_sum (h : HasD i j f d a) : Continuous (fun V => d V + a V) := by
  have hk := (continuous_const (y := Complex.I⁻¹)).mul h.imag.continuous_deriv
  change Continuous (fun V => Complex.I⁻¹ * (Complex.I * (d V + a V))) at hk
  simpa only [inv_mul_cancel_left₀ Complex.I_ne_zero] using hk

omit [Nonempty E] in
theorem continuous_first (h : HasD i j f d a) : Continuous d := by
  have he : d = fun V => ((d V + a V) + (d V - a V)) / 2 := by funext V; ring
  exact he ▸ ((h.continuous_sum.add h.real.continuous_deriv).div_const _)

omit [Nonempty E] in
theorem continuous_second (h : HasD i j f d a) : Continuous a := by
  have he : a = fun V => ((d V + a V) - (d V - a V)) / 2 := by funext V; ring
  exact he ▸ ((h.continuous_sum.sub h.real.continuous_deriv).div_const _)

theorem integral_zero (h : HasD i j f d a) : ∫ V, d V ∂unitaryHaarMeasure = 0 := by
  have hs := h.real.integral_zero
  have ht := h.imag.integral_zero
  have h₁ := integrable h.continuous_first
  have h₂ := integrable h.continuous_second
  rw [integral_sub h₁ h₂] at hs
  rw [integral_const_mul, integral_add h₁ h₂] at ht
  have hx := (mul_eq_zero.mp ht).resolve_left Complex.I_ne_zero
  linear_combination hs / 2 + hx / 2

/-- Dᵢⱼ has adjoint Dⱼᵢ for the normalized Haar integral. -/
theorem integration_by_parts (h : HasD i j f d a) (k : HasD i j g e b) :
    (∫ V, conj (f V) * e V ∂unitaryHaarMeasure) =
      ∫ V, conj (a V) * g V ∂unitaryHaarMeasure := by
  have hz := (h.conj.mul k).integral_zero
  have h₁ : Integrable (fun V => conj (f V) * e V) unitaryHaarMeasure :=
    integrable (h.continuous.star.mul k.continuous_first)
  have h₂ : Integrable (fun V => conj (a V) * g V) unitaryHaarMeasure :=
    integrable (h.continuous_second.star.mul k.continuous)
  have he (V : Frame E) : -conj (a V) * g V + conj (f V) * e V =
      conj (f V) * e V - conj (a V) * g V := by ring
  simp only [he] at hz
  rw [integral_sub h₁ h₂] at hz
  exact sub_eq_zero.mp hz

end HasD
end QuantumSwitch.Haar
