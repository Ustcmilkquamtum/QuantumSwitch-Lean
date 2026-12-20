import Accuracy.Score.Polar.Dual
import QuantumSwitch.Gaussian.Wirtinger
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Flat integration by parts on the physical success matrix

We work directly in the real vector space of complex matrices. The lift
depends antiholomorphically on K wherever K is invertible. Multiplication
by the density makes each lifted field compactly supported and smooth
even at the singular matrices. The two real directions V and i V give
the Wirtinger derivative with no complex conjugation in the trace pairing.
-/

open Matrix QIT MeasureTheory QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

open Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I]
  {φ : CMatrix I → ℝ} {f : CMatrix I → CMatrix I}
  {g u : CMatrix I → ℂ} {K : CMatrix I}

/-- On a zero of a nonnegative density the whole weighted field vanishes. -/
theorem dual_zero (_hφ : ContDiff ℝ 1 φ) (hn : ∀ V, 0 ≤ φ V) (hz : φ K = 0) :
    dual φ K = 0 := by
  have hm : IsLocalMin φ K := Filter.Eventually.of_forall fun X => hz.le.trans (hn X)
  simp [dual, scalarD, hm.fderiv_eq_zero]

private def part (g : CMatrix I → ℂ) (K V : CMatrix I) : ℂ :=
  (fderiv ℝ g K V - Complex.I * fderiv ℝ g K (Complex.I • V)) / 2

private theorem part_mul (hg : DifferentiableAt ℝ g K) (hu : DifferentiableAt ℝ u K)
    (V : CMatrix I) :
    part (fun X => g X * u X) K V = part g K V * u K + g K * part u K V := by
  simp only [part, fderiv_fun_mul hg hu, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem part_entry (hf : DifferentiableAt ℝ f K) (i j : I) (V : CMatrix I) :
    part (fun X => f X i j) K V = D f K V i j := by
  change part (entry i j ∘ f) K V = _
  rw [part, ((entry i j).hasFDerivAt.comp K hf.hasFDerivAt).fderiv, D_apply]
  simp only [ContinuousLinearMap.comp_apply, entry_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, div_eq_inv_mul]

private theorem part_real (hφ : DifferentiableAt ℝ φ K) (V : CMatrix I) :
    part (fun X => (φ X : ℂ)) K V = scalarD φ K V := by
  change part (Complex.ofRealCLM ∘ φ) K V = _
  rw [part, (Complex.ofRealCLM.hasFDerivAt.comp K hφ.hasFDerivAt).fderiv]
  rfl

private theorem scalarD_sum (φ : CMatrix I → ℝ) (K V : CMatrix I) (i : I) :
    (∑ a, ∑ b, V a b * scalarD φ K (elementary a b)) = scalarD φ K V := by
  let T := (fderiv ℝ φ K).smulRight (1 : CMatrix I)
  have h (W : CMatrix I) : scalarD φ K W = complexPart T W i i := by
    simp [scalarD, complexPart, T, Matrix.smul_apply, div_eq_inv_mul, Complex.real_smul]
  calc
    _ = complexPart T (∑ a, ∑ b, V a b • elementary a b) i i := by
      simp only [h, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    _ = _ := by rw [elementary_sum, h]

private def weight (φ : CMatrix I → ℝ) (B : CMatrix I) (a b : I) (K : CMatrix I) : ℂ :=
  (φ K : ℂ) * lift K B a b

private theorem weight_smooth (hφ : ContDiff ℝ 1 φ)
    (hu : ∀ K ∈ tsupport φ, IsUnit K) (B : CMatrix I) (a b : I) :
    ContDiff ℝ 1 (weight φ B a b) := by
  rw [contDiff_iff_contDiffAt]
  intro X
  by_cases hx : X ∈ tsupport φ
  · have h : IsUnit Xᴴ := (hu X hx).star
    have hi : ContDiffAt ℝ 1 (fun Y : CMatrix I => Y⁻¹) Xᴴ := by
      simp_rw [Matrix.nonsing_inv_eq_ringInverse]
      exact contDiffAt_ringInverse ℝ h.unit
    have hl : ContDiffAt ℝ 1 (fun Y : CMatrix I => lift Y B) X :=
      (hi.comp X (adjoint I).contDiff.contDiffAt).mul contDiffAt_const
    exact (Complex.ofRealCLM.contDiff.comp hφ).contDiffAt.mul
      ((entry a b).contDiff.contDiffAt.comp X hl)
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with Y hY
    simp [weight, show φ Y = 0 from hY]

private theorem weight_support (hs : HasCompactSupport φ) (B : CMatrix I) (a b : I) :
    HasCompactSupport (weight φ B a b) := by
  apply HasCompactSupport.intro hs
  intro X hx
  simp [weight, image_eq_zero_of_notMem_tsupport hx]

private theorem part_weight (hφ : ContDiff ℝ 1 φ) (hu : ∀ K ∈ tsupport φ, IsUnit K)
    (B : CMatrix I) (a b : I) (K V : CMatrix I) :
    part (weight φ B a b) K V = scalarD φ K V * lift K B a b := by
  by_cases hx : K ∈ tsupport φ
  · have hk := hu K hx
    have h₁ := hφ.differentiable (by simp) K
    have h₂ := lift_diff hk B
    have h₃ : DifferentiableAt ℝ (fun X => (φ X : ℂ)) K :=
      Complex.ofRealCLM.differentiableAt.comp K h₁
    have h₄ : DifferentiableAt ℝ (fun X => lift X B a b) K :=
      (entry a b).differentiableAt.comp K h₂
    unfold weight
    rw [part_mul h₃ h₄, part_entry h₂, divergence_free hk, part_real h₁]
    simp
  · have h₁ := notMem_tsupport_iff_eventuallyEq.mp hx
    have h₂ : weight φ B a b =ᶠ[nhds K] (fun _ => 0) := by
      filter_upwards [h₁] with Y hY
      simp [weight, show φ Y = 0 from hY]
    simp [part, scalarD, h₁.fderiv_eq, h₂.fderiv_eq]

variable (ν : Measure (CMatrix I)) [Measure.IsAddHaarMeasure ν]

private theorem integral_deriv (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g)
    (V : CMatrix I) :
    Integrable (fun X => fderiv ℝ g X V) ν ∧ (∫ X, fderiv ℝ g X V ∂ν) = 0 := by
  have hd : Integrable (fun X => fderiv ℝ g X V) ν := by
    apply ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    exact (hs.fderiv ℝ).comp_left (g := fun L : CMatrix I →L[ℝ] ℂ => L V) rfl
  have hi := hg.continuous.integrable_of_hasCompactSupport (μ := ν) hs
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := g) (g := fun _ => (1 : ℂ)) (v := V) (μ := ν)
    (by simpa using hd) (by simp) (by simpa using hi)
    (fun X _ => hg.differentiable (by simp) X) (fun _ _ => differentiableAt_const _)
  exact ⟨hd, by simpa using h.symm⟩

private theorem part_cont (hg : ContDiff ℝ 1 g) (V : CMatrix I) :
    Continuous (fun X => part g X V) := by
  have hc := hg.continuous_fderiv (by simp)
  exact ((hc.clm_apply continuous_const).sub
    (continuous_const.mul (hc.clm_apply continuous_const))).div_const _

private theorem part_parts (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g)
    (hu : ContDiff ℝ 1 u) (V : CMatrix I) :
    MeanIdentity ν (fun X => g X * part u X V) (fun X => -(part g X V * u X)) := by
  have hl : Integrable (fun X => g X * part u X V) ν := by
    apply (hg.continuous.mul (part_cont hu V)).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hs
    intro X hx
    rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hr : Integrable (fun X => -(part g X V * u X)) ν := by
    apply ((part_cont hg V).mul hu.continuous).neg.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hs
    intro X hx
    have hz := (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq (𝕜 := ℝ)
    simp [part, hz]
  have he (X : CMatrix I) :
      g X * part u X V - -(part g X V * u X) = part (fun Y => g Y * u Y) X V := by
    rw [part_mul (hg.differentiable (by simp) X) (hu.differentiable (by simp) X),
      sub_neg_eq_add, add_comm]
  refine ⟨hl, hr, ?_⟩
  rw [← sub_eq_zero, ← integral_sub hl hr]
  simp_rw [he]
  have hm : HasCompactSupport (fun X => g X * u X) := hs.mul_right
  obtain ⟨h₁,h₂⟩ := integral_deriv ν (hg.mul hu) hm V
  obtain ⟨h₃,h₄⟩ := integral_deriv ν (hg.mul hu) hm (Complex.I • V)
  unfold part
  rw [integral_div, integral_sub h₁ (h₃.const_mul _), integral_const_mul, h₂, h₄]
  ring

omit [Fintype I] [DecidableEq I] [Measure.IsAddHaarMeasure ν] in
private theorem mean_sum {A : Type} [Fintype A] {F G : A → CMatrix I → ℂ}
    (h : ∀ i, MeanIdentity ν (F i) (G i)) :
    MeanIdentity ν (fun X => ∑ i, F i X) (fun X => ∑ i, G i X) := by
  have hl := fun i (_ : i ∈ Finset.univ) => (h i).left
  have hr := fun i (_ : i ∈ Finset.univ) => (h i).right
  refine ⟨integrable_finsetSum _ hl, integrable_finsetSum _ hr, ?_⟩
  rw [integral_finsetSum _ hl, integral_finsetSum _ hr]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

private theorem entry_parts (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hu : ∀ K ∈ tsupport φ, IsUnit K) (hf : ContDiff ℝ 1 f) (B : CMatrix I) (i j : I) :
    MeanIdentity ν (fun K => (φ K : ℂ) * D f K (lift K B) i j)
      (fun K => -(scalarD φ K (lift K B) * f K i j)) := by
  have h (a b : I) := part_parts ν (weight_smooth hφ hu B a b)
    (weight_support hs B a b) ((entry i j).contDiff.comp hf) (elementary a b)
  have hh := mean_sum ν (fun a => mean_sum ν (h a))
  have hl (K : CMatrix I) :
      (∑ a, ∑ b, weight φ B a b K * part (entry i j ∘ f) K (elementary a b)) =
      (φ K : ℂ) * D f K (lift K B) i j := by
    have h₀ (V : CMatrix I) :
        part (entry i j ∘ f) K V = D f K V i j :=
      part_entry (hf.differentiable (by simp) K) i j V
    conv => rhs; rw [← elementary_sum (lift K B)]
    simp only [weight, h₀, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hr (K : CMatrix I) :
      (∑ a, ∑ b, -(part (weight φ B a b) K (elementary a b) * (entry i j ∘ f) K)) =
      -(scalarD φ K (lift K B) * f K i j) := by
    simp only [part_weight hφ hu, Function.comp_apply, entry_apply, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
    rw [← scalarD_sum φ K (lift K B) i]
    simp only [mul_comm (scalarD _ _ _)]
  simpa only [hl, hr] using hh

/-- Flat integration by parts for any normalization of additive Haar measure.
The support condition guarantees smooth lifting in a neighborhood of the
weight, and the response may be any continuously differentiable matrix map. -/
theorem flat_parts [Nonempty I] (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hu : ∀ K ∈ tsupport φ, IsUnit K) (hf : ContDiff ℝ 1 f) :
    MeanIdentity ν (fun K => (φ K : ℂ) * J f K)
      (fun K => (dual φ K * f K).trace) := by
  have h := mean_sum ν (fun i => mean_sum ν (fun j =>
    entry_parts ν hφ hs hu hf (center (elementary i j)) j i))
  have hl (K : CMatrix I) : (φ K : ℂ) * J f K =
      (Fintype.card I : ℂ)⁻¹ * ∑ i, ∑ j,
        (φ K : ℂ) * D f K (lift K (center (elementary i j))) j i := by
    rw [J_entry, div_eq_inv_mul, mul_left_comm]
    simp only [Finset.mul_sum]
  have hr (K : CMatrix I) : (dual φ K * f K).trace =
      (Fintype.card I : ℂ)⁻¹ * ∑ i, ∑ j,
        -(scalarD φ K (lift K (center (elementary i j))) * f K j i) := by
    simp only [dual, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
      elementary, Matrix.trace_single_mul, one_mul, smul_eq_mul, Finset.sum_neg_distrib,
      neg_mul, mul_neg]
  simp_rw [hl, hr]
  refine ⟨h.left.const_mul _, h.right.const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, h.eq]

end QuantumSwitch.Accuracy.Score.Polar
