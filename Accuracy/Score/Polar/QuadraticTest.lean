import Accuracy.Score.Polar.Marginal
import QuantumSwitch.Gaussian.SquareMean

/-! # The variance of one Hermitian quadratic test -/

open Matrix QIT MeasureTheory QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate ComplexStarModule
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

theorem mean_re : (∫ z, z.re ∂standardOne) = 0 := by
  have h := rotation_integral (by simp : ‖(-1:ℂ)‖ = 1) (fun z => (z.re:ℂ))
  simp only [neg_one_mul,Complex.neg_re,integral_complex_ofReal,integral_neg,
    Complex.ofReal_inj] at h
  linarith

theorem moment_re : (∫ z, z.re^2 ∂standardOne) = 1/2 := by
  have h := rotation_integral Complex.norm_I (fun z => ((z.re^2:ℝ):ℂ))
  simp only [Complex.I_mul_re, neg_sq, integral_complex_ofReal, Complex.ofReal_inj] at h
  have hi : Integrable (fun z : ℂ => z.re^2) standardOne := by
    refine (norm_moment_integrable 1).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Nat.mul_one]
    linarith [Complex.sq_norm_sub_sq_re z,sq_nonneg z.im]
  have ht := integral_sub (norm_moment_integrable 1) hi
  simp only [Nat.mul_one, Complex.sq_norm_sub_sq_re, h] at ht
  have he : (∫ z, ‖z‖^2 ∂standardOne) = 1 := (norm_moment 1).trans (by simp)
  linarith

variable {I : Type} [Fintype I] [DecidableEq I]

def test (v : Vec I) (Y : Herm I) : ℝ := (⟪v, action Y.val v⟫_ℂ).re

theorem test_eval (v : Vec I) (Y : Herm I) :
    test v Y = (star v.ofLp ⬝ᵥ (Y.val *ᵥ v.ofLp)).re := by
  rw [test, EuclideanSpace.inner_eq_star_dotProduct, action_apply, dotProduct_comm]

theorem test_continuous (v : Vec I) : Continuous (test v) := by
  rw [show test v = (fun Y => (star v.ofLp ⬝ᵥ (Y.val *ᵥ v.ofLp)).re)
    from funext (test_eval v)]
  have hc : Continuous (fun Y : Herm I =>
      ∑ i, star v.ofLp i * ∑ j, Y.val i j * v.ofLp j) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      (continuous_finsetSum _ fun j _ =>
        (((Wirtinger.entry i j).continuous).comp continuous_subtype_val).mul continuous_const)
  exact Complex.continuous_re.comp hc

omit [DecidableEq I] in
theorem quadratic_adjoint (X : CMatrix I) (v : I → ℂ) :
    star v ⬝ᵥ (Xᴴ *ᵥ v) = conj (star v ⬝ᵥ (X *ᵥ v)) := by
  rw [star_dotProduct v (Xᴴ *ᵥ v),star_mulVec,Matrix.conjTranspose_conjTranspose,← dotProduct_mulVec]
  rfl

variable [Nonempty I]

theorem sample_test (v : Vec I) (x : Raw I) :
    test v (sample x) = σ I * (⟪v, action (array x) v⟫_ℂ).re := by
  rw [test_eval,EuclideanSpace.inner_eq_star_dotProduct,action_apply,
    dotProduct_comm _ (star v.ofLp)]
  change (star v.ofLp ⬝ᵥ ((σ I • (ℜ (array x) : CMatrix I)) *ᵥ v.ofLp)).re =
    σ I * (star v.ofLp ⬝ᵥ (array x *ᵥ v.ofLp)).re
  rw [realPart_apply_coe, Matrix.star_eq_conjTranspose, smul_mulVec, smul_mulVec,
    add_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_add, quadratic_adjoint]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.conj_re]
  ring

theorem test_law {v : Vec I} (hv : ‖v‖ = 1) :
    (normal I).map (test v) = standardOne.map (fun z => σ I * z.re) := by
  have hs := test_scalar hv hv
  have he : test v ∘ sample = (fun z : ℂ => σ I * z.re) ∘
      (fun x => ⟪v,action (array x) v⟫_ℂ) := funext (sample_test v)
  have hm : Measurable (fun z : ℂ => σ I * z.re) := by fun_prop
  rw [normal,Measure.map_map (test_continuous v).measurable (sample_continuous I).measurable,
    he,← Measure.map_map hm hs.measurable, hs.map_eq]

theorem test_moments {v : Vec I} (hv : ‖v‖ = 1) :
    (∫ Y, test v Y ∂normal I) = 0 ∧
    (∫ Y, test v Y ^ 2 ∂normal I) = (2 * rate I)⁻¹ := by
  have h (f : ℝ → ℝ) (hf : Continuous f) :
      (∫ Y, f (test v Y) ∂normal I) = ∫ z, f (σ I * z.re) ∂standardOne := by
    have hm : Measurable (fun z : ℂ => σ I * z.re) := by fun_prop
    rw [← integral_map (test_continuous v).measurable.aemeasurable hf.aestronglyMeasurable,
      test_law hv, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  constructor
  · simpa [integral_const_mul, mean_re] using h id continuous_id
  rw [h (fun t => t^2) (by fun_prop)]
  simp_rw [mul_pow,integral_const_mul,moment_re]
  rw [σ,inv_pow,mul_pow,show (root I)^2 = (Fintype.card I:ℝ) from
    Real.sq_sqrt (by positivity),rate]
  field_simp
  ring

end QuantumSwitch.Accuracy.Score.Polar
