import Accuracy.Optimal.Moderate.Gaussian.Plateau
import Accuracy.Optimal.Moderate.Gaussian.Order

/-! # The boundary term is exponentially small in every coordinate -/

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Prior
open Lower Lower.Frame Gaussian

variable {k : ℕ}

theorem good_zero (k : ℕ) : Good (0 : Draw k) := by
  intro j
  rw [entry_eq,show array (draw (0 : Draw k) j) = 0 by rfl,smul_zero,norm_zero]
  exact zero_le_one.trans C_ge

namespace Law

variable (p : Law k) (i : Axis k) {F : Draw k → ℂ} {M : ℝ}

def boundary (F : Draw k → ℂ) (x : Draw k) := wir i (fun y => (p.w y:ℂ)) x * F x

theorem weight_regular : ContDiff ℝ 1 (fun y => (p.w y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp p.regular

theorem boundary_int (hf : Continuous F) : Integrable (p.boundary i F) (standard (Axis k)) :=
  ((continuous_wir i p.weight_regular).mul hf).integrable_of_hasCompactSupport
    (compact_wir i p.w_compact).mul_right

theorem boundary_zero {x : Draw k} (hx : x ∉ tsupport p.w) : p.boundary i F x = 0 := by
  have hs : tsupport (fun y => (p.w y : ℂ)) ⊆ tsupport p.w := by
    refine closure_mono fun x h => ?_
    exact fun hx => h (by simp [show p.w x = 0 from hx])
  rw [boundary,wir_off i (fun h => hx (hs h)),zero_mul]

variable [NeZero k]

theorem boundary_le (h : ∀ x, Good x → ‖F x‖ ≤ M) (x : Draw k) :
    ‖p.boundary i F x‖ ≤ ((core k)ᶜ).indicator (fun _ => 3 * k * M) x := by
  have hm := (norm_nonneg _).trans (h 0 (good_zero _))
  by_cases hx : x ∈ core k
  · rw [Set.indicator_of_notMem (not_not.mpr hx),boundary,slope_zero p hx,zero_mul,norm_zero]
  rw [Set.indicator_of_mem (show x ∈ (core k)ᶜ from hx)]
  by_cases hs : x ∈ tsupport p.w
  · rw [boundary,norm_mul]
    exact mul_le_mul (p.slope i x) (h x (p.support x hs)) (norm_nonneg _) (by positivity)
  rw [p.boundary_zero i hs,norm_zero]
  positivity

theorem boundary_mean (hf : Continuous F) (h : ∀ x, Good x → ‖F x‖ ≤ M) :
    ‖∫ x, p.boundary i F x ∂standard (Axis k)‖ ≤
      3 * Real.exp (-28*k) * (3*k*M) := by
  have hm := (norm_nonneg _).trans (h 0 (good_zero _))
  have hs := (core_closed k).measurableSet.compl
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (p.boundary_int i hf).norm
    ((integrable_const _).indicator hs) (p.boundary_le i h)).trans ?_)
  rw [integral_indicator_const _ hs,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (core_tail k) (by positivity)

theorem normalized_boundary (hf : Continuous F) (h : ∀ x, Good x → ‖F x‖ ≤ M) :
    ‖(p.normal:ℂ)⁻¹ * (scale k:ℂ) * ∫ x, p.boundary i F x ∂standard (Axis k)‖ ≤
      M * Real.exp (-(k:ℝ)) := by
  have hm := (norm_nonneg _).trans (h 0 (good_zero _))
  have hk : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (NeZero.pos k)
  have hl : scale k ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hk)
  have he : 18*(k:ℝ) ≤ Real.exp (27*k) := by linarith [Real.add_one_le_exp (27*k)]
  have hs := mul_le_mul_of_nonneg_right he (Real.exp_pos (-28*k)).le
  rw [← Real.exp_add,show 27*(k:ℝ) + -28*k = -k by ring] at hs
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos p.normal_pos,abs_of_pos (scale_pos k)]
  refine (mul_le_mul (mul_le_mul p.normal_inv hl (scale_pos _).le (by norm_num))
    (p.boundary_mean i hf h) (norm_nonneg _) (by norm_num)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hs hm]

end Law
end QuantumSwitch.Accuracy.Optimal.Moderate.Prior
