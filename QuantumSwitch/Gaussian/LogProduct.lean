import QuantumSwitch.Gaussian.LogChoice
import QuantumSwitch.Gaussian.ProductMoment

/-! # The logarithmic Wishart bound in the product Wick comparison -/

open Matrix MeasureTheory Finset Real
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

def logFactor : ℝ := 80^2 * exp 1

theorem logFactor_pos : 0 < logFactor := by unfold logFactor; positivity

theorem log_root_cost (k r : ℕ) (hr : 0 < r) :
    let p := 2*logHalf r
    (k:ℝ)^(2*p) * (r * (80 * (r:ℝ))^p)^2 ≤
      (r:ℝ)^p * (logFactor * (k:ℝ)^2 * r)^p := by
  intro p
  rw [mul_pow (r:ℝ)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (log_power_cost hr) (sq_nonneg _)) (by positivity)).trans_eq ?_
  change (k:ℝ)^(2*p) * (exp 1 ^ p * ((80 * (r:ℝ))^p)^2) = _
  rw [pow_mul (k:ℝ),← pow_mul (80 * (r:ℝ)),Nat.mul_comm p,pow_mul (80 * (r:ℝ)),
    ← mul_pow,← mul_pow,← mul_pow,logFactor]
  ring

variable {K R : Type} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
  [Nonempty R]

theorem log_trace_expectation (hk : Fintype.card R ≤ Fintype.card K) :
    let p := 2*logHalf (Fintype.card R)
    (Fintype.card R:ℝ)^p * (∫ z, (centeredTrace p z).re ∂doubles ((K × R) × K)) ≤
      (Fintype.card K:ℝ)^(2*p) * (Fintype.card R * (80 * (Fintype.card R:ℝ))^p)^2 := by
  dsimp only
  rw [centered_moment K R (Nat.mul_pos (by decide) (logHalf_pos _))]
  refine (separated_sum Fintype.card_pos hk).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => loops_nonneg _ _) (log_loop_bound R) 2) (by positivity)

theorem log_centered_control (hk : Fintype.card R ≤ Fintype.card K) :
    Integrable (fun z => ‖centeredGram z‖) (doubles ((K × R) × K)) ∧
    (∫ z, ‖centeredGram z‖ ∂doubles ((K × R) × K)) ≤
      logFactor * (Fintype.card K:ℝ)^2 * Fintype.card R := by
  let m := logHalf (Fintype.card R)
  have hp : 0 < 2*m := Nat.mul_pos (by decide) (logHalf_pos _)
  have hi : Integrable (fun z => (centeredTrace (2*m) z).re)
      (doubles ((K × R) × K)) := (trace_integrable K R hp).re
  have h (z : Draw K R × Draw K R) :
      ‖centeredGram z‖^(2*m) ≤ (centeredTrace (2*m) z).re :=
    trace_dominates (centered_star z) _
  have hf := centered_continuous.norm.aestronglyMeasurable (μ := doubles ((K × R) × K))
  refine ⟨(power_integrable hp hf (fun _ => norm_nonneg _) hi h).1,?_⟩
  have hg := logFactor_pos
  refine le_of_pow_le_pow_left₀ hp.ne' (by positivity) ((mean_power_le hp hf
    (fun _ => norm_nonneg _) hi h).trans ?_)
  exact le_of_mul_le_mul_left ((log_trace_expectation hk).trans
    (log_root_cost _ _ Fintype.card_pos)) (by positivity)

theorem log_gaussian_bound (hk : Fintype.card R ≤ Fintype.card K) :
    gaussianOrder K R ≤ logFactor * (Fintype.card K:ℝ)^2 * Fintype.card R +
      (Fintype.card K:ℝ)^3 := by
  obtain ⟨hi,he⟩ := log_centered_control hk
  have h₁ := integral_mono (draw_sq_integrable K R)
    (hi.add (integrable_const ((Fintype.card K:ℝ)^3))) uncenter
  rw [Pi.add_def,integral_add hi (integrable_const _)] at h₁
  simpa [gaussianOrder] using h₁.trans (add_le_add he le_rfl)

theorem log_centered_normalized [Nonempty K] (hk : Fintype.card R ≤ Fintype.card K) :
    (∫ z, ‖centeredGram z‖ / (Fintype.card K:ℝ)^3 ∂doubles ((K × R) × K)) ≤
      80^2 * exp 1 * ((Fintype.card R:ℝ) / Fintype.card K) := by
  rw [integral_div,div_le_iff₀ (by positivity)]
  refine (log_centered_control hk).2.trans_eq ?_
  unfold logFactor
  field_simp

end QuantumSwitch.Gaussian
