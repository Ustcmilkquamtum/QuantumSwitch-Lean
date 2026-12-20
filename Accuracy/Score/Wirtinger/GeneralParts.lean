import Accuracy.Score.Wirtinger.Localization
import Accuracy.Score.Wirtinger.Normalization

/-!
# Integration by parts for all smooth matrix responses

The identity holds for every globally C¹ response. Neither polynomial
dependence nor invariance of the response under the left action is
assumed. The independent Gaussian and Haar variables form the sample
space for the score.
-/

open Matrix QIT Filter MeasureTheory QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {f : CMatrix I → CMatrix I} {p : ℝ} {x : Raw I} (u : Cutoff I)

theorem rotate_integrable (hf : Continuous f) (K : CMatrix I) :
    Integrable (fun U : Orbit I => f (act U K)) unitaryHaarMeasure := by
  have hc : Continuous (fun U : Orbit I => f (act U K)) :=
    hf.comp ((act_continuous I).clm_apply continuous_const)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem test_average (hf : Continuous f) (K B : CMatrix I) :
    (B * average f K).trace =
      ∫ U : Orbit I, (B * f (act U K)).trace ∂unitaryHaarMeasure := by
  simp only [Matrix.trace_mul_comm B]
  exact ((traceTest B).toContinuousLinearMap.integral_comp_comm (rotate_integrable hf K)).symm

theorem smooth_parts (hf : ContDiff ℝ 1 f) (hp : 0 < p) (hq : p ≤ 1/4) :
    MeanIdentity (standard (I × I))
      (fun x => u.g x * ∫ U, J f (point p x U) ∂unitaryHaarMeasure)
      (fun x => u.g x * ∫ U, (S u p x * f (point p x U)).trace ∂unitaryHaarMeasure) := by
  let R := fun x => center (localized u f p x)
  have hr : Smooth R := by
    intro i j
    exact (entry i j).contDiff.comp (((centering I).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
      (localized_smooth u hf hp hq))
  have hh := score_identity u hr
  have h₁ : (fun x => u.g x * ∫ U, J f (point p x U) ∂unitaryHaarMeasure) =
      fun x => factor I p * (u.g x * divergence R x) := by
    funext x
    by_cases hx : x ∈ tsupport u.g
    · change u.g x * (∫ U, J f (act U (seed p x)) ∂unitaryHaarMeasure) =
        factor I p * (u.g x * divergence (fun y => center (localized u f p y)) x)
      rw [← orbit_J hf (seed_unit hp hq (scaled_le u x hx)), localized_divergence u hf hp hq hx,
        mul_left_comm, ← mul_assoc (factor I p), factor_cancel I hp, one_mul]
    have hz : u.g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    rw [hz, zero_mul, zero_mul, mul_zero]
  have h₂ : (fun x => u.g x * ∫ U, (S u p x * f (point p x U)).trace ∂unitaryHaarMeasure) =
      fun x => factor I p * (R x * u.densityScore x).trace := by
    funext x
    by_cases hx : x ∈ tsupport u.g
    · change u.g x • (∫ U, (S u p x * f (act U (seed p x))).trace ∂unitaryHaarMeasure) = _
      rw [← test_average hf.continuous, ← localized_agrees u f p hx, ← Matrix.trace_smul,
        ← Matrix.smul_mul, S_weighted, weighted, Matrix.smul_mul, Matrix.trace_smul,
        Matrix.trace_mul_comm, ← center_dual]
      rfl
    have hz : u.g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    rw [hz, zero_mul, u.off x hx, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
  rw [h₁,h₂]
  exact ⟨hh.left.const_mul _, hh.right.const_mul _, by
    rw [integral_const_mul, integral_const_mul, hh.eq]⟩

def expectation (p : ℝ) (g : Raw I → CMatrix I → ℂ) : ℂ :=
  (∫ x, u.g x * ∫ U, g x (point p x U) ∂unitaryHaarMeasure ∂standard (I × I)) / (Z u:ℂ)

theorem expectation_one (p : ℝ) : expectation u p (fun _ _ => 1) = 1 := by
  simp only [expectation, integral_const, probReal_univ, one_smul, mul_one, Z_integral,
    div_self (Complex.ofReal_ne_zero.mpr (Z_pos u).ne')]

theorem normalized_parts (hf : ContDiff ℝ 1 f) (hp : 0 < p) (hq : p ≤ 1/4) :
    expectation u p (fun _ K => J f K) =
      expectation u p (fun x K => (S u p x * f K).trace) := by
  rw [expectation, expectation, (smooth_parts u hf hp hq).eq]

end QuantumSwitch.Accuracy.Score.Wirtinger
