import Accuracy.Score.Polar.Gradient

/-! # Derivative of the prescribed cutoff density -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexStarModule ComplexConjugate ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem pair_real (H V : Herm I) :
    ((H.val * V.val).trace.re : ℂ) = (H.val * V.val).trace := by
  apply Complex.conj_eq_iff_re.mp
  have hh : H.valᴴ = H.val := H.property
  have hv : V.valᴴ = V.val := V.property
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    hh, hv, Matrix.trace_mul_comm]

theorem energy_deriv (H V : Herm I) :
    fderiv ℝ energy H V = 2 * (H.val * V.val).trace.re := by
  have hd := (tr I).hasFDerivAt.comp H ((incl I).hasFDerivAt.mul' (incl I).hasFDerivAt)
  change fderiv ℝ (tr I ∘ ((incl I : Herm I → CMatrix I) * (incl I : Herm I → CMatrix I))) H V = _
  rw [hd.fderiv]
  change (H.val * V.val + V.val * H.val).trace.re = _
  rw [Matrix.trace_add, Matrix.trace_mul_comm V.val, Complex.add_re, two_mul]

theorem bell_deriv (H V : Herm I) :
    fderiv ℝ bell H V = -2 * rate I * bell H * (H.val * V.val).trace.re := by
  have h := ((energy_smooth I).differentiable (by simp) H).hasFDerivAt
  have he := (h.const_mul (rate I)).neg.exp
  have he' : fderiv ℝ bell H V = bell H * -(rate I * fderiv ℝ energy H V) :=
    congrArg (fun L => L V) he.fderiv
  rw [he']
  change bell H * -(rate I * fderiv ℝ energy H V) = _
  rw [energy_deriv]
  ring

def density (w : Window I) (a : ℝ) (H : Herm I) := a * (w.ξ H * bell H)

theorem density_smooth (w : Window I) (a : ℝ) : ContDiff ℝ ∞ (density w a) :=
  contDiff_const.mul (w.smooth.mul (bell_smooth I))

theorem density_nonneg (w : Window I) {a : ℝ} (ha : 0 ≤ a) (H : Herm I) : 0 ≤ density w a H :=
  mul_nonneg ha (mul_nonneg (w.bounds H).1 (bell_pos H).le)

theorem density_support (w : Window I) (a : ℝ) : tsupport (density w a) ⊆ tsupport w.ξ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro H hx
  apply subset_closure
  change w.ξ H ≠ 0
  intro hh
  exact hx (by simp [density,hh])

theorem density_compact (w : Window I) (a : ℝ) : HasCompactSupport (density w a) :=
  w.compact.of_isClosed_subset (isClosed_tsupport _) (density_support w a)

theorem density_grad (w : Window I) (a : ℝ) (H : Herm I) :
    grad (density w a) H =
      (a * bell H) • grad w.ξ H - (2 * rate I * density w a H) • H.val := by
  have hf := (w.smooth.differentiable (by simp) H).hasFDerivAt
  have hg := ((bell_smooth I).differentiable (by simp) H).hasFDerivAt
  have hd := (hf.mul hg).const_mul a
  apply represent_eq
  intro V
  rw [Matrix.sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, grad_eval, ← pair_real, Complex.real_smul, Complex.real_smul]
  have he : fderiv ℝ (density w a) H V =
      a * (w.ξ H * fderiv ℝ bell H V + bell H * fderiv ℝ w.ξ H V) :=
    congrArg (fun L => L V) hd.fderiv
  rw [he, bell_deriv, density]
  push_cast
  ring

theorem density_grad_bound [Nonempty I] (w : Window I) {a : ℝ} (ha : 0 ≤ a) (H : Herm I) :
    ‖grad (density w a) H‖ ≤ 8 * (a * bell H) + (7/8 * rate I) * density w a H := by
  have h₁ := (bell_pos H).le
  have h₂ := density_nonneg w ha H
  have h₃ : 0 ≤ rate I := by unfold rate; positivity
  rw [density_grad]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm 8]
    exact mul_le_mul_of_nonneg_left (grad_bound w H) (by positivity)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  by_cases hx : w.ξ H = 0
  · simp [density,hx]
  have hh : ‖H.val‖ ≤ 7/16 := w.support H (subset_closure hx)
  calc
    _ ≤ 2 * rate I * density w a H * (7/16) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end QuantumSwitch.Accuracy.Score.Polar
