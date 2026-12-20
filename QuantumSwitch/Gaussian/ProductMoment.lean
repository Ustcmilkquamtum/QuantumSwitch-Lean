import QuantumSwitch.Gaussian.Gain
import QuantumSwitch.Gaussian.MeanPower
import QuantumSwitch.Gaussian.Comparison

/-! # The norm of the centered Gaussian product Gram matrix -/

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

def gramFactor : ℝ := 2 * 648^2

theorem gramFactor_pos : 0 < gramFactor := by unfold gramFactor; norm_num

theorem root_cost (k r : ℕ) :
    let p := 2*r
    (k:ℝ)^(2*p) * (r * (648 * (r:ℝ))^p)^2 ≤
      (r:ℝ)^p * (gramFactor * (k:ℝ)^2 * r)^p := by
  intro p
  have hr : (r:ℝ)^2 ≤ 2^p := by
    have he : (r:ℝ) ≤ 2^r := by exact_mod_cast r.lt_two_pow_self.le
    exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (by rw [← pow_mul,Nat.mul_comm r])
  rw [mul_pow (r:ℝ)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
    (by positivity)).trans_eq ?_
  rw [pow_mul (k:ℝ),← pow_mul (648 * (r:ℝ)),Nat.mul_comm p,pow_mul (648 * (r:ℝ)),
    ← mul_pow,← mul_pow,← mul_pow,gramFactor]
  ring

variable {K R : Type} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]

omit [DecidableEq K] [Fintype R] in
theorem centered_star (z : Draw K R × Draw K R) : (centeredGram z)ᴴ = centeredGram z := by
  simp [centeredGram]

omit [DecidableEq K] in
omit [Fintype R] in
theorem centered_continuous : Continuous (centeredGram (K := K) (R := R)) :=
  (drawMap_continuous.matrix_conjTranspose.matrix_mul drawMap_continuous).sub continuous_const

variable [Nonempty R]

theorem centered_control (K R : Type) [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    [Nonempty R] (hk : Fintype.card R ≤ Fintype.card K) :
    Integrable (fun z => ‖centeredGram z‖) (doubles ((K × R) × K)) ∧
    (∫ z, ‖centeredGram z‖ ∂doubles ((K × R) × K)) ≤
      gramFactor * (Fintype.card K:ℝ)^2 * Fintype.card R := by
  have hp : 0 < 2 * Fintype.card R := by positivity
  have hi : Integrable (fun z => (centeredTrace (2*Fintype.card R) z).re)
      (doubles ((K × R) × K)) := (trace_integrable K R hp).re
  have h (z : Draw K R × Draw K R) :
      ‖centeredGram z‖^(2*Fintype.card R) ≤ (centeredTrace (2*Fintype.card R) z).re :=
    trace_dominates (centered_star z) _
  have hf := centered_continuous.norm.aestronglyMeasurable (μ := doubles ((K × R) × K))
  refine ⟨(power_integrable hp hf (fun _ => norm_nonneg _) hi h).1,?_⟩
  have hg := gramFactor_pos
  refine le_of_pow_le_pow_left₀ hp.ne' (by positivity) ((mean_power_le hp hf
    (fun _ => norm_nonneg _) hi h).trans ?_)
  exact le_of_mul_le_mul_left ((trace_expectation K R hk).trans (root_cost _ _)) (by positivity)

omit [DecidableEq K] in
theorem uncenter (z : Draw K R × Draw K R) :
    ‖drawMap z‖^2 ≤ ‖centeredGram z‖ + (Fintype.card K:ℝ)^3 := by
  rw [← gram_norm,centeredGram]
  refine (norm_le_norm_sub_add _ ((Fintype.card K:ℂ)^3 • (1 : Matrix (R × R) (R × R) ℂ))).trans_eq ?_
  rw [norm_smul,norm_pow,Complex.norm_natCast,norm_one,mul_one]

theorem gaussian_bound (K R : Type) [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
    [Nonempty R] (hk : Fintype.card R ≤ Fintype.card K) :
    gaussianOrder K R ≤ gramFactor * (Fintype.card K:ℝ)^2 * Fintype.card R +
      (Fintype.card K:ℝ)^3 := by
  obtain ⟨hi,he⟩ := centered_control K R hk
  have h₁ := integral_mono (draw_sq_integrable K R)
    (hi.add (integrable_const ((Fintype.card K:ℝ)^3))) uncenter
  rw [Pi.add_def,integral_add hi (integrable_const _)] at h₁
  simpa [gaussianOrder] using h₁.trans (add_le_add he le_rfl)

end QuantumSwitch.Gaussian
