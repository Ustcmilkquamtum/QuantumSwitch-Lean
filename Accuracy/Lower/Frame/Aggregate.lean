import Accuracy.Lower.Frame.Score

/-!
# Comparing the ideal and simulated averages

The common normalization is the square of the single-metric mass.
The cost of the score observable is integrated before the error is
estimated. This contributes the factor k² after Bell normalization.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory

variable {k : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {J : Type} [Fintype J] {K ε R : ℝ}

namespace Law

def total (l : Law k μ K) (d : Diagram k J) (a : Array2 k J) : ℂ :=
  ∫ z, (l.density z : ℂ) * l.response d a z ∂μ.prod μ

def mass (l : Law k μ K) := ∫ z, l.density z ∂μ.prod μ

theorem mass_lower (l : Law k μ K) : 1 / 4 ≤ l.mass := by
  unfold mass density
  rw [integral_prod_mul]
  nlinarith only [l.w_mass]

omit [SFinite μ] in
theorem density_nonneg (l : Law k μ K) (z : Ω × Ω) : 0 ≤ l.density z :=
  mul_nonneg (l.w_nonneg _) (l.w_nonneg _)

omit [SFinite μ] in
theorem density_support (l : Law k μ K) {z : Ω × Ω} (hz : l.density z ≠ 0) :
    z.1 ∈ l.region ∧ z.2 ∈ l.region := by
  constructor
  · by_contra h
    exact hz (by rw [density,l.w_off z.1 h,zero_mul])
  · by_contra h
    exact hz (by rw [density,l.w_off z.2 h,mul_zero])

omit [SFinite μ] in
theorem score_support (l : Law k μ K) {z : Ω × Ω} (hz : l.score z ≠ 0) :
    z.1 ∈ l.region ∧ z.2 ∈ l.region := by
  constructor
  · by_contra h
    exact hz (l.score_left h z.2)
  · by_contra h
    exact hz (l.score_right h z.1)

omit [SFinite μ] in
theorem total_ideal (l : Law k μ K) :
    l.total (chainDiagram k) (chainArray k) = (l.mass : ℂ) * (baseline k l.I : ℂ) := by
  have he (z : Ω × Ω) :
      (l.density z : ℂ) * l.response (chainDiagram k) (chainArray k) z =
        (l.density z : ℂ) * (baseline k l.I : ℂ) := by
    by_cases hz : l.density z = 0
    · simp [hz]
    obtain ⟨hx,hy⟩ := l.density_support hz
    rw [response,chain_response,leading,l.tr _ hx,l.tr _ hy,baseline]
    push_cast
    ring
  rw [total]
  simp_rw [he]
  rw [integral_mul_const,integral_complex_ofReal,mass]

theorem total_bound (l : Law k μ K) (d : Diagram k J) (a : Array2 k J)
    (h : ∀ z : Ω × Ω, z.1 ∈ l.region → z.2 ∈ l.region → ‖l.response d a z‖ ≤ R) :
    ‖l.total d a‖ ≤ l.mass * R := by
  rw [total,mass,← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((l.w_integrable.mul_prod l.w_integrable).mul_const R) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  change ‖(l.density z : ℂ) * l.response d a z‖ ≤ l.density z * R
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (l.density_nonneg z)]
  by_cases hz : l.density z = 0
  · simp [hz]
  obtain ⟨hx,hy⟩ := l.density_support hz
  exact mul_le_mul_of_nonneg_left (h z hx hy) (l.density_nonneg z)

omit [SFinite μ] in
theorem measured_zero (l : Law k μ K) (d : Diagram k J) (a : Array2 k J)
    {z : Ω × Ω} (hz : l.score z = 0) : l.measured d a z = 0 := by
  simp [measured,Diagram.measured_apply,against,hz]

theorem total_error [NeZero k] (l : Law k μ K) (d : Diagram k J) (a : Array2 k J)
    (hε : 0 ≤ ε) (he : ∀ z : Ω × Ω, z.1 ∈ l.region → z.2 ∈ l.region →
      ‖l.measured d a z - l.measured (chainDiagram k) (chainArray k) z‖ ≤ l.cost z * (4 * ε)) :
    ‖l.total d a - l.total (chainDiagram k) (chainArray k)‖ ≤ 4 * K * k^2 * ε := by
  have hd := l.transfer d a
  have hi := l.transfer (chainDiagram k) (chainArray k)
  rw [total,total,← integral_sub hd.left hi.left,(hd.sub hi).eq]
  have hb : ∀ z : Ω × Ω, ‖l.measured d a z - l.measured (chainDiagram k) (chainArray k) z‖ ≤
      l.cost z * (4 * ε) := by
    intro z
    by_cases hz : l.score z = 0
    · rw [l.measured_zero d a hz, l.measured_zero _ _ hz, sub_self, norm_zero]
      exact mul_nonneg (l.cost_positive z).le (by positivity)
    obtain ⟨hx,hy⟩ := l.score_support hz
    exact he z hx hy
  refine (norm_integral_le_of_norm_le
    ((l.cost_integrable.mul_const (4 * ε)).const_mul (((k : ℝ)⁻¹)^3)) ?_).trans ?_
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [← mul_sub,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hb z) (by positivity)
  · rw [integral_const_mul,integral_mul_const]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l.cost_mean
      (by positivity : 0 ≤ 4 * ε)) (by positivity : 0 ≤ ((k : ℝ)⁻¹)^3)).trans (le_of_eq ?_)
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    field_simp

theorem squeeze [NeZero k] (l : Law k μ K) (d : Diagram k J) (a : Array2 k J)
    (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (h : ∀ z : Ω × Ω, z.1 ∈ l.region → z.2 ∈ l.region → ‖l.response d a z‖ ≤ R)
    (he : ∀ z : Ω × Ω, z.1 ∈ l.region → z.2 ∈ l.region →
      ‖l.measured d a z - l.measured (chainDiagram k) (chainArray k) z‖ ≤ l.cost z * (4 * ε)) :
    baseline k l.I ≤ R + 16 * K * k^2 * ε := by
  have hm := l.mass_lower
  have hp : 0 < l.mass := by linarith only [hm]
  have hi : ‖l.total (chainDiagram k) (chainArray k)‖ = l.mass * baseline k l.I := by
    rw [l.total_ideal,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (baseline_nonneg k l.I)]
  have ht := norm_sub_le (l.total d a)
    (l.total d a - l.total (chainDiagram k) (chainArray k))
  rw [sub_sub_cancel,hi] at ht
  apply (mul_le_mul_iff_right₀ hp).mp
  have hh := mul_le_mul_of_nonneg_right hm
    (by positivity : 0 ≤ 16 * K * (k : ℝ)^2 * ε)
  linarith only [ht,hh,l.total_error d a hε he,l.total_bound d a h]

end Law
end QuantumSwitch.Accuracy.Lower.Frame
