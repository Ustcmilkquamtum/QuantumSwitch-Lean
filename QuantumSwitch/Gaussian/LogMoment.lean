import QuantumSwitch.Gaussian.LogTail
import QuantumSwitch.Gaussian.LoopBounds
import QuantumSwitch.Gaussian.BlockNorm

/-!
# Square Wishart moments for the logarithmic trace method

On the tail, use half the exponential moment for the monomial and
the other half for the net cardinality. This gives the factorial
bound directly from the same moment that supplies the tail estimate.
-/

open Matrix MeasureTheory Finset Real
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

theorem tail_power_envelope {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) (p : ℕ) :
    u^p ≤ 64^p + ((p.factorial:ℝ) * (16/r)^p * exp (-(4*r))) * exp (r*u/8) := by
  by_cases h : u ≤ 64
  · exact (pow_le_pow_left₀ hu h _).trans (le_add_of_nonneg_right (by positivity))
  have he := (div_le_iff₀ (by positivity : 0 < (p.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (r*u/16) (by positivity : 0 ≤ r*u/16) p)
  have ht := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (16/r)^p)
  rw [← mul_pow,show r*u/16 * (16/r) = u by field_simp] at ht
  refine ht.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
  rw [mul_assoc _ (exp (-(4*r))),← exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (by positivity) |>.trans_eq
    (mul_comm ..)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem covariance_power (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : ℕ) :
    Integrable (fun x => ‖sampleCovariance x‖^p) (standard (I × I)) ∧
    (∫ x, ‖sampleCovariance x‖^p ∂standard (I × I)) ≤
      64^p + (p.factorial : ℝ) * (16 / Fintype.card I)^p := by
  obtain ⟨hi,hm⟩ := single_net_mgf I
  let r := (Fintype.card I:ℝ)
  have hr : 0 < r := by unfold r; positivity
  let c := (p.factorial : ℝ) * (16 / r)^p * exp (-(4*r))
  have hc : 0 ≤ c := by unfold c; positivity
  have he (x : I × I → ℂ) :
      ‖sampleCovariance x‖^p ≤ 64^p + c * exp (‖array x‖^2 / 8) := by
    have ht := tail_power_envelope (norm_nonneg (sampleCovariance x)) hr p
    have ha : r * ‖sampleCovariance x‖ = ‖array x‖^2 := by
      rw [sample_covariance_norm,mul_div_cancel₀ _ hr.ne']
    rwa [ha] at ht
  have hm' := (integrable_const (μ := standard (I × I)) ((64:ℝ)^p)).add (hi.const_mul c)
  have hf : Integrable (fun x => ‖sampleCovariance x‖^p) (standard (I × I)) := by
    refine hm'.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · simp_rw [sample_covariance_norm]
      exact (((array_continuous.norm.pow 2).div_const _).pow p).aestronglyMeasurable
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact he x
  refine ⟨hf,(integral_mono hf hm' he).trans ?_⟩
  rw [Pi.add_def,integral_add (integrable_const _) (hi.const_mul c),integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  refine add_le_add_right ((mul_le_mul_of_nonneg_left (hm.trans (half_net_cost _)) hc).trans_eq ?_) _
  change _ * exp (4*r) = _
  unfold c
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

theorem covariance_trace_estimate (A : Matrix I I ℂ) (p : ℕ) :
    (A^p).trace.re ≤ Fintype.card I * ‖A‖^p := by
  refine (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans ?_
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => (entry_control (A^p) i i).trans
    (norm_pow_le _ _))).trans_eq (by simp))

omit [Nonempty I] in
theorem covariance_trace (x : I × I → ℂ) (p : ℕ) :
    ((sampleCovariance x)^p).trace.re = (Fintype.card I : ℝ)⁻¹ ^ p * (wishart p x).re := by
  rw [sampleCovariance,smul_pow,Matrix.trace_smul]
  simp only [wishart,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

theorem covariance_factorial (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    {p : ℕ} (hp : 0 < p) :
    (∫ x, ((sampleCovariance x)^p).trace.re ∂standard (I × I)) ≤
      Fintype.card I * (64^p + (p.factorial : ℝ) * (16 / Fintype.card I)^p) := by
  have hi : Integrable (fun x => ((sampleCovariance x)^p).trace.re) (standard (I × I)) := by
    simp_rw [covariance_trace]
    exact (wishart_integrable I hp).re.const_mul _
  obtain ⟨ha,hb⟩ := covariance_power I p
  refine (integral_mono hi (ha.const_mul _) (fun x => covariance_trace_estimate _ p)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem covariance_moment (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    {p : ℕ} (hp : 0 < p) (hf : p.factorial ≤ (Fintype.card I)^p) :
    (∫ x, ((sampleCovariance x)^p).trace.re ∂standard (I × I)) ≤ Fintype.card I * 80^p := by
  refine (covariance_factorial I hp).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h₁ := mul_le_mul_of_nonneg_right
    (show (p.factorial:ℝ) ≤ (Fintype.card I:ℝ)^p by exact_mod_cast hf)
    (by positivity : 0 ≤ (16 / (Fintype.card I:ℝ))^p)
  rw [← mul_pow,mul_div_cancel₀ _ (by positivity : (Fintype.card I:ℝ) ≠ 0)] at h₁
  refine (add_le_add_right h₁ _).trans ((pow_add_pow_le (by norm_num) (by norm_num) hp.ne').trans_eq ?_)
  norm_num

theorem single_net_moment (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    {p : ℕ} (hp : 0 < p) (hu : p ≤ Fintype.card I) :
    (∫ x, ((sampleCovariance x)^p).trace.re ∂standard (I × I)) ≤ Fintype.card I * 80^p :=
  covariance_moment I hp ((Nat.factorial_le_pow p).trans (Nat.pow_le_pow_left hu _))

end QuantumSwitch.Gaussian
