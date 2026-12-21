import Accuracy.Optimal.Moderate.Gaussian.Mean

/-! # Transfer scalar inequalities from the physical support to prior means -/

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior.Law
open Lower Lower.Frame Gaussian

variable {k : ℕ} (p : Law k) {F G : Draw k → ℂ} {b : ℝ}

theorem mean_re (hf : Continuous F) :
    (p.mean F).re = p.normal⁻¹ * ∫ x, p.w x * (F x).re ∂standard (Axis k) := by
  rw [mean,← Complex.ofReal_inv,Complex.re_ofReal_mul]
  congr 1
  refine (integral_re (p.weighted hf)).symm.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => Complex.re_ofReal_mul _ _)

theorem weighted_re (hf : Continuous F) :
    Integrable (fun x => p.w x * (F x).re) (standard (Axis k)) := by
  have ht : Integrable (fun x => ((p.w x:ℂ) * F x).re) (standard (Axis k)) := (p.weighted hf).re
  simpa only [Complex.re_ofReal_mul] using ht

theorem mean_mono (hf : Continuous F) (hg : Continuous G)
    (h : ∀ x, Good x → (F x).re ≤ (G x).re) : (p.mean F).re ≤ (p.mean G).re := by
  rw [p.mean_re hf,p.mean_re hg]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (p.weighted_re hf) (p.weighted_re hg) ?_) (inv_nonneg.mpr p.normal_pos.le)
  intro x
  by_cases hx : x ∈ tsupport p.w
  · exact mul_le_mul_of_nonneg_left (h x (p.support _ hx)) (p.bounds x).1
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem mean_le (hf : Continuous F) (h : ∀ x, Good x → (F x).re ≤ b) : (p.mean F).re ≤ b := by
  have he := p.mean_mono hf (continuous_const (y:=(b:ℂ))) h
  rwa [p.mean_const,Complex.ofReal_re] at he

theorem le_mean (hf : Continuous F) (h : ∀ x, Good x → b ≤ (F x).re) : b ≤ (p.mean F).re := by
  have he := p.mean_mono (continuous_const (y:=(b:ℂ))) hf h
  rwa [p.mean_const,Complex.ofReal_re] at he

theorem norm_mean_le (hf : Continuous F) (h : ∀ x, Good x → ‖F x‖ ≤ b) :
    ‖p.mean F‖ ≤ b := by
  have hi := p.regular.continuous.integrable_of_hasCompactSupport (μ:=standard (Axis k)) p.compact
  rw [mean,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p.normal_pos,inv_mul_le_iff₀ p.normal_pos,normal,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (p.weighted hf).norm (hi.mul_const b) ?_)
  intro x
  change ‖(p.w x:ℂ) * F x‖ ≤ p.w x * b
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.bounds x).1]
  by_cases hx : x ∈ tsupport p.w
  · exact mul_le_mul_of_nonneg_left (h x (p.support _ hx)) (p.bounds x).1
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem norm_mean_sub_le (hf : Continuous F) (hg : Continuous G)
    (h : ∀ x, Good x → ‖F x - G x‖ ≤ b) : ‖p.mean F - p.mean G‖ ≤ b := by
  rw [← p.mean_sub hf hg]
  exact p.norm_mean_le (hf.sub hg) h

end QuantumSwitch.Accuracy.Optimal.Moderate.Prior.Law
