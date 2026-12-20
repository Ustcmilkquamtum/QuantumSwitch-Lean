import Accuracy.Score.Polar.Theorem
import Accuracy.Score.Wirtinger.Observed

/-! # Applying the physical score to the reference marginal -/

open Matrix QIT MeasureTheory QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {K L : CMatrix I} {p w δ : ℝ}

omit [Nonempty I] in
theorem trace_error {T : CMatrix I} (ht : T.trace = 0) (R D : CMatrix I) :
    ‖(T * R).trace - (T * D).trace‖ ≤ ‖T‖ * traceNorm (center R - center D) := by
  have hz : center T = T := by simp [center,scalar,ht]
  have hc (M : CMatrix I) : (center M * T).trace = (T * M).trace := by
    rw [center_dual, hz, Matrix.trace_mul_comm]
  by_cases h : T = 0
  · simp [h]
  rw [← hc, ← hc, ← Matrix.trace_sub, ← Matrix.sub_mul]
  exact dual_bound _ T (norm_pos_iff.mpr h) le_rfl

omit [Nonempty I] in
theorem prediction_center (h : Test p K L) (w : ℝ) :
    prediction w L = center ((w : ℂ) • Wirtinger.ideal K) := by
  unfold Wirtinger.ideal Wirtinger.gram prediction
  rw [h.complete,sub_sub_cancel,smul_smul,center_smul,div_eq_mul_inv]

variable {A : Type} {m q : A → ℕ} (F : ∀ j, Branch I (m j) (q j)) (s : Finset A)

theorem observed_target (μ : Measure (CMatrix I)) [IsProbabilityMeasure μ]
    (T : CMatrix I → CMatrix I) (ht : ∀ K, (T K).trace = 0) (hi : Integrable T μ)
    (hb : (∫ K, ‖T K‖ ∂μ) ≤ 2048 / p)
    (hk : ∀ᵐ K ∂μ, IsUnit K ∧ ∃ L, Test p K L)
    (hparts : ∀ r : CMatrix I → CMatrix I, ContDiff ℝ 1 r →
      MeanIdentity μ (Wirtinger.J r) (fun K => (T K * r K).trace))
    (he : ∀ K L, Test p K L → traceNorm (center (physical F s K L) - prediction w L) ≤ δ) :
    ‖(∫ K, Wirtinger.J (Wirtinger.observed F s) K ∂μ) - Wirtinger.idealValue I w‖ ≤
      2048 / p * δ := by
  have hd : 0 ≤ δ := by
    obtain ⟨K,_,L,hL⟩ := hk.exists
    exact (traceNorm_nonneg _).trans (he K L hL)
  have hr := hparts _ (Wirtinger.observed_smooth F s)
  have ht' := hparts Wirtinger.ideal ((Wirtinger.idealMetric_smooth I).comp
    (Wirtinger.gram_smooth I))
  have hu : Wirtinger.idealValue I w = (w:ℂ) * ∫ K, Wirtinger.J Wirtinger.ideal K ∂μ := by
    rw [Wirtinger.ideal_probability μ (hk.mono fun _ h => h.1), Wirtinger.idealValue]
    ring
  rw [hr.eq,hu,ht'.eq,← integral_const_mul,← integral_sub hr.right (ht'.right.const_mul _)]
  refine (norm_integral_le_of_norm_le (hi.norm.mul_const δ) ?_).trans ?_
  · filter_upwards [hk] with K hK
    obtain ⟨L,hL⟩ := hK.2
    have hc : Lᴴ * L = 1 - Wirtinger.gram K := by
      rw [Wirtinger.gram,hL.complete,sub_sub_cancel]
    rw [Wirtinger.observed_eq F s hc,← smul_eq_mul (w:ℂ),← Matrix.trace_smul,← Matrix.mul_smul]
    refine (trace_error (ht K) _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← prediction_center hL]
    exact he K L hL
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hb hd

end QuantumSwitch.Accuracy.Score.Polar
