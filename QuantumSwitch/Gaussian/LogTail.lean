import QuantumSwitch.Gaussian.LogNet

/-! # The square Wishart tail with the constants of the supplement -/

open Matrix MeasureTheory Finset Real
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

def sampleCovariance {I : Type} [Fintype I] (x : I × I → ℂ) : Matrix I I ℂ :=
  (Fintype.card I : ℝ)⁻¹ • ((array x)ᴴ * array x)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem sample_covariance_norm (x : I × I → ℂ) :
    ‖sampleCovariance x‖ = ‖array x‖^2 / (Fintype.card I : ℝ) := by
  rw [sampleCovariance,norm_smul,gram_norm,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

theorem single_net_tail_raw (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (t : ℝ) :
    (standard (I × I)).real {x | t < ‖sampleCovariance x‖} ≤
      5^(2*Fintype.card I) * 2^Fintype.card I * exp (-(Fintype.card I:ℝ)*t/8) := by
  obtain ⟨hi,hm⟩ := single_net_mgf I
  let u : ℝ := (Fintype.card I:ℝ)*t/8
  have h := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => (exp_pos _).le)) hi (exp u)
  rw [neg_mul,neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos u).le).trans
    (h.trans hm)
  intro x hx
  change t < ‖sampleCovariance x‖ at hx
  rw [sample_covariance_norm,lt_div_iff₀ (by positivity)] at hx
  exact exp_le_exp.mpr (by unfold u; linarith)

theorem single_net_tail (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    {t : ℝ} (ht : 64 ≤ t) :
    (standard (I × I)).real {x | t < ‖sampleCovariance x‖} ≤
      exp (-(Fintype.card I:ℝ)*t/16) := by
  refine (single_net_tail_raw I t).trans
    ((mul_le_mul_of_nonneg_right (half_net_cost _) (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

end QuantumSwitch.Gaussian
