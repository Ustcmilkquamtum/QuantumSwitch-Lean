import QuantumSwitch.Stinespring.Programming.Rotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Shared continuous phase

Uniform random phase on a full circle. Orthogonality of integer
characters implements dephasing by one total flag count, while leaving
the entire fixed-count matrix block intact.
-/

namespace QuantumSwitch.DME

open MeasureTheory Real

noncomputable section

def angleLaw : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Set.Ioc 0 (2 * π))

instance : IsProbabilityMeasure angleLaw where
  measure_univ := by
    rw [angleLaw, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      ENNReal.ofReal_ne_top

theorem phase_character (a b : ℕ) (θ : ℝ) :
    phase (-θ) ^ a * star (phase (-θ) ^ b) =
      Complex.exp (((a : ℂ) - b) * Complex.I * θ) := by
  rw [star_pow, phase_star, neg_neg, phase, phase, neg_neg, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integral_character {c : ℂ} (hc : c ≠ 0)
    (h : Complex.exp (c * (↑(2 * π : ℝ) : ℂ)) = 1) :
    (∫ θ, Complex.exp (c * θ) ∂angleLaw) = 0 := by
  have D : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c)
      (Complex.exp (c * x)) x := by
    intro x
    conv => congr
    rw [← mul_div_cancel_right₀ (Complex.exp (c * x)) hc]
    apply ((Complex.hasDerivAt_exp _).comp x _).div_const c
    simpa only [mul_one] using! ((hasDerivAt_id (x : ℂ)).const_mul _).comp_ofReal
  rw [angleLaw, integral_smul_measure, ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_deriv_eq_sub' _ (funext fun x => (D x).deriv)
      fun x _ => (D x).differentiableAt]
  · rw [h]
    simp
  · fun_prop

theorem phase_orthogonal (a b : ℕ) :
    (∫ θ, phase (-θ) ^ a * star (phase (-θ) ^ b) ∂angleLaw) =
      if a = b then 1 else 0 := by
  simp_rw [phase_character]
  by_cases hab : a = b
  · simp [hab]
  rw [ite_eq_right hab]
  apply integral_character
  · exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab)) Complex.I_ne_zero
  rw [← phase_character]
  have hp : phase (-(2 * π)) = 1 := by
    rw [← phase_star, two_mul, phase_add, phase_pi]
    simp
  simp [hp]

end

end QuantumSwitch.DME
