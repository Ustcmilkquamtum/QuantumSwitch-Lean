import Accuracy.Optimal.Shared.Calibration.Norm

/-! # Gaussian moments of a real-linear test -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian

variable {T : Type} [Fintype T] {B : ℝ}

theorem inner_moment {I : Type} [Fintype I] (u : Vec I) (m : ℕ) :
    Integrable (fun x : I → ℂ => ‖⟪u,WithLp.toLp 2 x⟫_ℂ‖^(2*m)) (standard I) ∧
      (∫ x : I → ℂ, ‖⟪u,WithLp.toLp 2 x⟫_ℂ‖^(2*m) ∂standard I) =
        ‖u‖^(2*m) * (m.factorial:ℝ) := by
  by_cases h : u = 0
  · cases m <;> simp [h]
  let y := (‖u‖⁻¹:ℝ) • u
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hx : MeasurePreserving (fun x : I → ℂ => ⟪y,WithLp.toLp 2 x⟫_ℂ)
      (standard I) standardOne := by
    have he := Gaussian.scalar (star y.ofLp) (by rw [star_length,unit_length hy])
    exact he
  have hu (x : I → ℂ) :
      ‖⟪u,WithLp.toLp 2 x⟫_ℂ‖^(2*m) =
        ‖u‖^(2*m) * ‖⟪y,WithLp.toLp 2 x⟫_ℂ‖^(2*m) := by
    have he : u = (‖u‖:ℝ) • y := (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm
    conv_lhs => rw [he]
    rw [← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm,mul_pow]
  simp_rw [hu]
  refine ⟨(hx.integrable_comp_of_integrable (norm_moment_integrable m)).const_mul _,?_⟩
  rw [integral_const_mul,pull_integral hx (norm_moment_integrable m).aestronglyMeasurable,
    norm_moment]

theorem gaussian_linear (L : CMatrix T →ₗ[ℝ] ℝ) (hb : 0 ≤ B)
    (hl : ∀ A, |L A| ≤ B * hs A) (m : ℕ) :
    Integrable (fun x : T × T → ℂ => |L (array x)|^(2*m)) (standard (T × T)) ∧
      (∫ x : T × T → ℂ, |L (array x)|^(2*m) ∂standard (T × T)) ≤
        (B^2*m)^m := by
  let F : Vec (T × T) →L[ℝ] ℝ := (L.comp pack.symm.toLinearMap).toContinuousLinearMap
  let u := (InnerProductSpace.toDual ℝ _).symm F
  have hn : ‖u‖ ≤ B := by
    unfold u
    rw [LinearIsometryEquiv.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro x
    have he := hl (pack.symm x)
    rw [hs,LinearEquiv.apply_symm_apply] at he
    rw [Real.norm_eq_abs]
    exact he
  have he (x : T × T → ℂ) :
      |L (array x)|^(2*m) ≤ ‖⟪u,WithLp.toLp 2 x⟫_ℂ‖^(2*m) := by
    apply pow_le_pow_left₀ (abs_nonneg _)
    change |F (WithLp.toLp 2 x)| ≤ _
    rw [← InnerProductSpace.toDual_symm_apply]
    have hi (a b : Vec (T × T)) : ⟪a,b⟫_ℝ = (⟪a,b⟫_ℂ).re := by
      rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hi]
    exact Complex.abs_re_le_norm _
  obtain ⟨hi,hv⟩ := inner_moment u m
  have hf : Integrable (fun x : T × T → ℂ => |L (array x)|^(2*m)) (standard (T × T)) := by
    have hc := (L.continuous_of_finiteDimensional.comp array_continuous).abs.pow (2*m)
    exact hi.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact he x)
  refine ⟨hf,(integral_mono hf hi he).trans ?_⟩
  rw [hv,mul_pow,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _)
    (pow_le_pow_left₀ (norm_nonneg _) hn _) _) (by exact_mod_cast Nat.factorial_le_pow m)
    (by positivity) (by positivity)

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
