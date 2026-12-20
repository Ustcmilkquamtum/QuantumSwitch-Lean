import QuantumSwitch.Gaussian.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp

/-! # Exact radial survival function of a circular complex Gaussian -/

open Set Filter MeasureTheory MeasureTheory.Measure Real
open scoped Topology ENNReal
noncomputable section
namespace QuantumSwitch.Gaussian

theorem survival_radial {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioi t, x * exp (-x^2)) = exp (-t^2)/2 := by
  let g : ℝ → ℝ := fun x => -exp (-x^2)/2
  have hd (x : ℝ) (_ : x ∈ Ici t) : HasDerivAt g (x * exp (-x^2)) x := by
    convert (((((hasDerivAt_id' x).pow 2).neg).exp).neg.div_const 2) using 1
    norm_num
    ring
  have hl : Tendsto g atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0) (α := ℝ))
    simpa [Function.comp_def,g] using (h.neg.div_const (2 : ℝ))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x hx =>
    mul_nonneg (ht.trans (mem_Ioi.mp hx).le) (exp_pos _).le) hl]
  unfold g
  ring

theorem survival {t : ℝ} (ht : 0 ≤ t) :
    standardOne.real {z | t < ‖z‖} = exp (-t^2) := by
  let f : ℝ → ℝ := (Ioi t).indicator fun x => exp (-x^2)
  have he (z : ℂ) : {z : ℂ | t < ‖z‖}.indicator pdf z = π⁻¹ * f ‖z‖ := by
    simp [pdf, f,Set.indicator]
  have hx (x : ℝ) : x * f x = (Ioi t).indicator (fun y => y * exp (-y^2)) x := by
    simp [f,Set.indicator]
  rw [measureReal_def,one_apply, ENNReal.toReal_ofReal
    (integral_nonneg (fun z => (pdf_pos z).le)),← integral_indicator
      (measurableSet_lt measurable_const measurable_norm)]
  simp_rw [he]
  rw [integral_const_mul,integral_fun_norm_addHaar (volume : Measure ℂ) f]
  simp only [Complex.finrank_real_complex,show 2 - 1 = (1 : ℕ) by rfl, pow_one,smul_eq_mul,
    nsmul_eq_mul,hx,setIntegral_indicator measurableSet_Ioi,inter_eq_self_of_subset_right
      (Ioi_subset_Ioi ht),survival_radial ht,measureReal_def,Complex.volume_ball,
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.coe_toReal,NNReal.coe_real_pi]
  push_cast
  field_simp

end QuantumSwitch.Gaussian
