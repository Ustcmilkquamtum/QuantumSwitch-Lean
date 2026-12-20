import Accuracy.Score.Wirtinger.Family

/-!
# Exact physical target and trace-norm error

The centered response permits the sharper constant for the uncentered
score matrix. No derivative of a trace-norm approximation is estimated.
-/

open Matrix QIT QuantumSwitch.Gaussian MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {A : Type} {m q : A → ℕ} (u : Cutoff I) (H : ∀ j, Branch I (m j) (q j)) (s : Finset A)
  {p : ℝ} {x : Raw I}

def density (p : ℝ) (x : Raw I) := factor I p • u.densityScore x

theorem density_bound (hp : 0 < p) (x : Raw I) : ‖density u p x‖ ≤ 1024 / p := by
  have hr := root_pos I
  have hd : ‖u.densityScore x‖ ≤ 16 * root I := by
    by_cases hx : x ∈ tsupport u.g
    · exact u.score_bound x hx
    rw [u.off x hx, norm_zero]
    positivity
  rw [density, norm_smul, factor, norm_div, norm_neg, Complex.norm_ofNat, norm_mul, norm_mul,
    Complex.norm_natCast, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg (σ_pos I).le, mul_assoc p, σ_mul_card]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  field_simp
  ring

theorem density_test (p : ℝ) (x : Raw I) (M : CMatrix I) :
    u.g x * (S u p x * M).trace = (center M * density u p x).trace := by
  change u.g x • (S u p x * M).trace = _
  rw [← Matrix.trace_smul, ← Matrix.smul_mul, S_weighted, Matrix.trace_mul_comm,
    center_dual, density, center_smul]
  rfl

theorem family_dual (hp : 0 < p) (hq : p ≤ 1/4) :
    MeanIdentity (standard (I × I))
      (fun x => u.g x * integrand H s p x)
      (fun x => (center (response H s p x) * density u p x).trace) := by
  simp only [← density_test]
  exact family_parts u H s hp hq

def idealMetric (C : CMatrix I) := (Fintype.card I : ℂ)⁻¹ • (1 - C)ᵀ

omit [Nonempty I] in
theorem idealMetric_smooth (I : Type) [Fintype I] [DecidableEq I] :
    ContDiff ℝ 1 (idealMetric (I := I)) := by
  apply smooth_entries
  intro i j
  simp only [idealMetric, Matrix.smul_apply, Matrix.transpose_apply, Matrix.sub_apply, smul_eq_mul]
  exact contDiff_const.mul (contDiff_const.sub (entry j i).contDiff)

omit [Nonempty I] in
theorem idealMetric_slice (I : Type) [Fintype I] [DecidableEq I] (p : ℝ) :
    idealMetric (I := I) ∘ success p = fun x => (Fintype.card I : ℂ)⁻¹ • (erasure p x)ᵀ := by
  funext x
  simp only [Function.comp_apply, idealMetric, success, sub_sub_cancel]

def idealValue (I : Type) [Fintype I] (w : ℝ) : ℂ :=
  -(w:ℂ) * (1 - 1 / (Fintype.card I : ℂ)^2)

theorem target_dual (hp : 0 < p) (hq : p ≤ 1/4) (w : ℝ) :
    MeanIdentity (standard (I × I))
      (fun x => u.g x * idealValue I w)
      (fun x => (target p w x * density u p x).trace) := by
  have hs : Smooth (idealMetric (I := I) ∘ success p) := by
    rw [idealMetric_slice]
    exact ((erasure_jet p 0).transpose.smul _).smooth
  have h := parts u hp hq hs (idealMetric_smooth I)
  have h₁ : (fun x => u.g x * idealValue I w) =
      (fun x => (w:ℂ) * (u.g x * J (idealMetric ∘ gram) (seed p x))) := by
    funext x
    change _ = (w:ℂ) * (u.g x * J ideal (seed p x))
    by_cases hx : x ∈ tsupport u.g
    · rw [ideal_J (seed_unit hp hq (scaled_le u x hx)), idealValue]
      ring
    have hz : u.g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    rw [hz, zero_mul, zero_mul, mul_zero]
  have h₂ : (fun x => (target p w x * density u p x).trace) =
      (fun x => (w:ℂ) * (u.g x * (S u p x * idealMetric (success p x)).trace)) := by
    funext x
    rw [density_test, idealMetric, success, sub_sub_cancel, center_smul, target,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_assoc]
  rw [h₁,h₂]
  exact ⟨h.left.const_mul _, h.right.const_mul _, by
    rw [integral_const_mul, integral_const_mul, h.eq]⟩

theorem target_error {w δ : ℝ} (hp : 0 < p) (hq : p ≤ 1/4)
    (he : ∀ K L, Test p K L → traceNorm (center (physical H s K L) - prediction w L) ≤ δ) :
    ‖functional u H s p - idealValue I w‖ ≤ 2048 / p * δ := by
  have hd : 0 ≤ δ := by
    let x := (0 : Raw I)
    have hx : ‖scaled x‖ ≤ 1/2 := by
      have hz : array x = (0 : CMatrix I) := rfl
      rw [scaled, hz, smul_zero, norm_zero]; norm_num
    exact (traceNorm_nonneg _).trans (response_error H s hp hq he hx)
  have hr := family_dual u H s hp hq
  have ht := target_dual u hp hq w
  have hb : ‖(functional u H s p - idealValue I w) * (Z u : ℂ)‖ ≤ 1024 / p * δ := by
    rw [sub_mul, unscaled_eq, hr.eq, mul_comm (idealValue I w), ← Z_integral,
      ← integral_mul_const, ht.eq, ← integral_sub hr.right ht.right]
    suffices ∀ x, ‖(center (response H s p x) * density u p x).trace -
        (target p w x * density u p x).trace‖ ≤ 1024 / p * δ by
      simpa using norm_integral_le_of_norm_le_const (μ := standard (I × I))
        (Filter.Eventually.of_forall this)
    intro x
    rw [← Matrix.trace_sub, ← Matrix.sub_mul]
    by_cases hx : x ∈ tsupport u.g
    · apply (dual_bound _ _ (by positivity) (density_bound u hp x)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← traceNorm_neg, neg_sub]
      exact response_error H s hp hq he (scaled_le u x hx)
    rw [density, u.off x hx, smul_zero, Matrix.mul_zero, Matrix.trace_zero, norm_zero]
    positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Z_pos u).le] at hb
  have hb' := (mul_le_mul_of_nonneg_left (Z_ge u)
    (norm_nonneg (functional u H s p - idealValue I w))).trans hb
  have ha : 2048 / p * δ = 2 * (1024 / p * δ) := by ring
  rw [ha]; linarith

end QuantumSwitch.Accuracy.Score.Wirtinger
