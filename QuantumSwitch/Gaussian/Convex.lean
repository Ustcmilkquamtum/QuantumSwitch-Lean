import QuantumSwitch.Gaussian.Pairs

/-! # Jensen's inequality for the squared norm under a probability law -/

open MeasureTheory
noncomputable section
namespace QuantumSwitch.Gaussian

variable {Ω F : Type} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → F}

omit [NormedSpace ℝ F] in
theorem integrable_of_square (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => ‖f x‖^2) μ) : Integrable f μ := by
  exact (hi.add (integrable_const (1 : ℝ))).mono' hf
    (Filter.Eventually.of_forall fun x => show ‖f x‖ ≤ ‖f x‖^2 + 1 from
      by nlinarith [sq_nonneg (‖f x‖-1)])

theorem square_mean_le (hf : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => ‖f x‖^2) μ) :
    ‖∫ x, f x ∂μ‖^2 ≤ ∫ x, ‖f x‖^2 ∂μ := by
  have hn := (integrable_of_square hf hi).norm
  let c := ‖∫ x, f x ∂μ‖
  have hc : c ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm f
  have ht : (∫ x, 2*c*‖f x‖ ∂μ) ≤ (∫ x, ‖f x‖^2 + c^2 ∂μ) := by
    refine integral_mono (hn.const_mul _) (hi.add (integrable_const _)) (fun x => ?_)
    nlinarith [sq_nonneg (‖f x‖ - c)]
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,
    probReal_univ,one_smul] at ht
  change c^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ c from norm_nonneg _)]

end QuantumSwitch.Gaussian
