import Paper.Lower.Sharp.Result
import Paper.Lower.Sharp.Asymptotic
import Paper.Lower.Sharp.Observation
import Verification.Audit

/-!
# S3.4 at independent fixed rank fraction and replacement probability

Checks the order of the limits, the two-sided interference estimate
without any correctness assumption, and the original cost statement.
-/

open Filter Topology
open QuantumSwitch QuantumSwitch.Paper.Lower.Sharp

section

variable {T : ℕ → Register} {M N : ℕ → ℕ}
    (hd : Tendsto (fun n => Fintype.card (T n)) atTop atTop)
    (hq : Tendsto (fun n => ((M n + N n : ℕ) : ℝ) / (Fintype.card (T n) : ℝ)^2) atTop (𝓝 0))
    (c : ∀ n, SwitchCircuit (T n) (M n) (N n))

include hd hq

example :
    ∃ f g : ℕ → ℕ → ℝ → ℝ,
      (∀ n r, 1000 ≤ r → r ≤ Fintype.card (T n) → FromJoint (c n) r (f n r) (g n r)) ∧
      ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
        let S := statistic (fun n => Fintype.card (T n)) f δ η
        let W := statistic (fun n => Fintype.card (T n)) g δ η
        Tendsto W atTop (𝓝 0) ∧
        limsup (fun n => |S n - W n|) atTop ≤ 2 * Haar.errorConst 2560024 * δ^2 ∧
        limsup (fun n => |S n|) atTop ≤ 2 * Haar.errorConst 2560024 * δ^2 :=
  physical_interference hd hq c

example (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (hs : ∀ n, (c n).Simulates ε) :
    ∃ f : ℕ → ℕ → ℝ → ℝ,
      (∀ n r, 1000 ≤ r → r ≤ Fintype.card (T n) → FromCircuit (c n) r (f n r)) ∧
      ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
        let S := statistic (fun n => Fintype.card (T n)) f δ η
        1 - 2*ε - 4*η - (2+3*Haar.gramConstant)*δ ≤ liminf S atTop ∧
        liminf S atTop ≤ limsup S atTop ∧
        limsup S atTop ≤ 2 * Haar.errorConst 2560024 * δ^2 :=
  physical_limits hd hq h₀ h₁ c hs

end

example (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (⌈c * (d:ℝ)^2⌉₊ : ℕ∞) ≤ Q (.dim d) ε := by
  obtain ⟨c,hc,d₀,h⟩ := quadratic_cost h₀ h₁
  refine ⟨c,hc,d₀,fun d hd => ?_⟩
  have he : Fintype.card (Register.dim d) = d := Fintype.card_fin _
  simpa only [he] using h (.dim d) (he.symm ▸ hd)

run_cmd do
  for n in [``projection,``projection_orders,``chain_weak,``charge_forward,``charge_backward,
    ``signed_control,``mean_control,``pair_energy,``pattern_bound,``averaged_bound,
    ``signal_lower,``signal_upper,``circuit_signal,``window_wide,``window_ratio,``doubled_window,
    ``scaled_tail,``tail_zero,``rate_zero,``lower_limit,``upper_limit,``limits_at,``limits,
    ``quad_limit,``signal_limits,``physical_limits,``obstruction,``uniform,``quadratic,
    ``quadratic_cost,``difference_at,``quad_mean,``temporal_bound,``circuit_joint,
    ``measured_eq,``meanSignal_eq,``FromCircuit.integral,``FromJoint.fromCircuit,
    ``temporalCost_limit,``joint_limits,``physical_interference] do
    Verification.checkTheorem n
