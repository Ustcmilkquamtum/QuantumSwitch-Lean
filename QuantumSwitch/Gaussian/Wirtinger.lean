import QuantumSwitch.Gaussian.WirtingerBasic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts for standard circular Gaussian samples

Only the multiplier must be compactly supported. Its derivatives may
involve both the sampled coordinates and their conjugates.
-/

noncomputable section
namespace QuantumSwitch.Gaussian

open scoped ComplexConjugate
open MeasureTheory

structure MeanIdentity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℂ) : Prop where
  left : Integrable f μ
  right : Integrable g μ
  eq : (∫ x, f x ∂μ) = ∫ x, g x ∂μ

variable {I : Type} [Fintype I] [DecidableEq I] {f g : (I → ℂ) → ℂ}

omit [DecidableEq I] in
private theorem density_formula :
    (fun x : I → ℂ => (density x : ℂ)) =
      fun x => ((Real.pi⁻¹ ^ Fintype.card I : ℝ) : ℂ) *
        Complex.exp (0 - ∑ j, x j * conj (x j)) := by
  ext x : 1
  simp only [density,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_sum,
    Complex.sq_norm,Complex.mul_conj,zero_sub]

omit [DecidableEq I] in
theorem density_contDiff : ContDiff ℝ 1 (fun x : I → ℂ => (density x : ℂ)) := by
  rw [density_formula]
  have hn (j : I) : ContDiff ℝ 1 (fun x : I → ℂ => conj (x j)) :=
    Complex.conjCLE.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun x : I → ℂ => x j))
  fun_prop

theorem wir_density (i : I) (x : I → ℂ) :
    wir i (fun y => (density y : ℂ)) x = -conj (x i) * (density x : ℂ) := by
  have hf (j : I) (_ : j ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y : I → ℂ => y j * conj (y j)) x := by fun_prop
  have hg (j : I) : wir i (fun y => y j * conj (y j)) x =
      if j = i then conj (x j) else 0 := by
    rw [wir_mul i (by fun_prop : DifferentiableAt ℝ (fun y => y j) x)
      (by fun_prop : DifferentiableAt ℝ (fun y => conj (y j)) x)]
    simp
  have hu : DifferentiableAt ℝ (fun y => 0 - ∑ j, y j * conj (y j)) x :=
    (differentiableAt_const (0:ℂ)).sub (DifferentiableAt.fun_sum hf)
  conv => rhs; rw [congrFun (density_formula (I := I)) x]
  rw [density_formula, wir_const_mul i _ hu.cexp,wir_exp i hu,
    wir_sub i (differentiableAt_const (0:ℂ)) (DifferentiableAt.fun_sum hf),wir_sum i _ hf]
  simp only [wir_const, hg,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

omit [DecidableEq I] in
private theorem compact_integrable_deriv (v : I → ℂ) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) : Integrable (fun x => fderiv ℝ g x v) := by
  apply ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
  exact (hs.fderiv ℝ).comp_left (g := fun L : (I → ℂ) →L[ℝ] ℂ => L v) rfl

omit [DecidableEq I] in
private theorem integral_deriv_zero (v : I → ℂ) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) : (∫ x, fderiv ℝ g x v) = 0 := by
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have ht := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := g) (g := fun _ => (1:ℂ)) (v := v) (μ := volume)
    (by simpa using compact_integrable_deriv v hg hs)
    (by simp)
    (by simpa using hi) (fun x _ => hg.differentiable (by simp) x)
    (fun _ _ => differentiableAt_const _)
  simpa using ht.symm

theorem integral_wir_zero (i : I) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    (∫ x, wir i g x) = 0 := by
  unfold wir
  rw [integral_div,integral_sub (compact_integrable_deriv _ hg hs)
    ((compact_integrable_deriv _ hg hs).const_mul _),integral_const_mul,
    integral_deriv_zero _ hg hs,integral_deriv_zero _ hg hs]
  ring

private theorem from_derivative (i : I) (L R H : (I → ℂ) → ℂ)
    (hl : Continuous L) (hr : Continuous R) (hsl : HasCompactSupport L)
    (hsr : HasCompactSupport R) (hc : ContDiff ℝ 1 H) (hs : HasCompactSupport H)
    (he : ∀ x, (density x : ℂ) * (L x - R x) = wir i H x) :
    MeanIdentity (standard I) L R := by
  have hi := hl.integrable_of_hasCompactSupport (μ := standard I) hsl
  have hj := hr.integrable_of_hasCompactSupport (μ := standard I) hsr
  refine ⟨hi,hj,?_⟩
  rw [← sub_eq_zero,← integral_sub hi hj,standard_integral]
  simp only [Complex.real_smul,he]
  exact integral_wir_zero i hc hs

private theorem weighted_derivative (i : I) (hg : ContDiff ℝ 1 g)
    (hf : ContDiff ℝ 1 f) (x : I → ℂ) :
    (density x : ℂ) * (g x * wir i f x - (conj (x i)*g x - wir i g x)*f x) =
      wir i (fun y => (density y : ℂ) * (g y * f y)) x := by
  rw [wir_mul i (density_contDiff.differentiable (by simp) x)
    ((hg.mul hf).differentiable (by simp) x),wir_density,
    wir_mul i (hg.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  ring

theorem wir_ibp (i : I) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g)
    (hf : ContDiff ℝ 1 f) :
    MeanIdentity (standard I) (fun x => g x * wir i f x)
      (fun x => (conj (x i)*g x - wir i g x)*f x) := by
  refine from_derivative i _ _ _ ?_ ?_ ?_ ?_ (density_contDiff.mul (hg.mul hf)) ?_
    (weighted_derivative i hg hf)
  · exact hg.continuous.mul (continuous_wir i hf)
  · have hc : Continuous (fun x : I → ℂ => conj (x i)) := by fun_prop
    exact ((hc.mul hg.continuous).sub (continuous_wir i hg)).mul hf.continuous
  · apply HasCompactSupport.intro hs
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  · apply HasCompactSupport.intro hs
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,wir_off i hx,mul_zero,sub_zero,zero_mul]
  · apply HasCompactSupport.intro hs
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,mul_zero]

end QuantumSwitch.Gaussian
