import QuantumSwitch.Gaussian.LowerSingular

/-! # Scalar tests of arbitrary variance -/

open Matrix MeasureTheory Real Finset
noncomputable section
namespace QuantumSwitch.Gaussian

variable {I : Type} [Fintype I]

theorem scalar_bound (v : I → ℂ) {B t : ℝ} (ht : 0 ≤ t) (hv : lengthSq v ≤ B) :
    (standard I).real {x | t*√B < ‖∑ i, x i * v i‖} ≤ exp (-t^2) := by
  by_cases hz : lengthSq v = 0
  · rw [(lengthSq_eq_zero v).mp hz]
    simp [not_lt.mpr (show 0 ≤ t * √B by positivity), (exp_pos _).le]
  have hp := lt_of_le_of_ne (lengthSq_nonneg v) (Ne.symm hz)
  let r := √(lengthSq v)
  have hr : 0 < r := sqrt_pos.mpr hp
  have hr' : r^2 = lengthSq v := sq_sqrt hp.le
  let w := (r:ℂ)⁻¹ • v
  have hw : lengthSq w = 1 := by
    rw [show w = _ from rfl,lengthSq_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,inv_pow,hr',inv_mul_cancel₀ hz]
  have he : v = (r:ℂ) • w := (smul_inv_smul₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0) v).symm
  refine le_trans ?_ ((pull_le (scalar w hw) {z | t < ‖z‖}).trans_eq (survival ht))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change t*√B < ‖∑ i, x i * v i‖ at hx
  have hid : ∑ i, x i * v i = (r:ℂ) * ∑ i, x i * w i := by
    conv_lhs => rw [he]
    simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rw [hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at hx
  exact (mul_lt_mul_iff_right₀ hr).mp (lt_of_le_of_lt
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hv) ht) hx)

end QuantumSwitch.Gaussian
