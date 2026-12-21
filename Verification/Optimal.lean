import Accuracy.Optimal.Theorem
import Verification.Audit

/-! # Acceptance tests for the uniform query bound and separation -/

open QuantumSwitch QuantumSwitch.Accuracy QuantumSwitch.Accuracy.Optimal
open Asymptotics
open scoped Topology

/- S5.14 applies to every larger padded schedule. Write out the load
   and the threshold so that this check is independent of their names. -/
example : ∃ K : ℕ, 1 ≤ K ∧ ∃ a : ℝ, 0 < a ∧ ∃ k₀ : ℕ,
    ∀ {d k M N q : ℕ} {ε : ℝ}, k₀ ≤ k → 8*K^2*k ≤ d → 2 ≤ d →
      0 < ε → ε ≤ 1/4 → M + N ≤ q → Real.sqrt k ≤ (q : ℝ) / (k : ℝ)^2 →
      ∀ C : SwitchCircuit (.dim d) M N, C.Simulates ε →
        a ≤ (((q : ℝ) / (k : ℝ)^2)^3 + k * ((q : ℝ) / (k : ℝ)^2)^2) * ε :=
  Precision.estimate

/- The actual simulator, its count M+N before padding and the universal
   constant are part of this type. No estimate or model axiom is an input. -/
example : ∃ a : ℝ, 0 < a ∧ ∀ {d M N : ℕ} {ε : ℝ}, 2 ≤ d → 0 < ε → ε ≤ 1/4 →
    ∀ c : SwitchCircuit (.dim d) M N, c.Simulates ε →
      a * (d : ℝ)^6 ≤ ((M + N : ℕ) : ℝ)^3 * ε :=
  uniform_lower

example : ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    (⌈c * (d : ℝ)^2 / ε^(1/3 : ℝ)⌉₊ : ℕ∞) ≤ Q (.dim d) ε :=
  cost_lower

example : ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ d : {n : ℕ // 2 ≤ n}, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    Q (.dim d.val) ε ≠ ⊤ ∧
    b * (d.val : ℝ)^2 / ε^(1/3 : ℝ) ≤ ((Q (.dim d.val) ε).toNat : ℝ) ∧
    ((Q (.dim d.val) ε).toNat : ℝ) ≤ C * (d.val : ℝ)^2 / ε^(1/3 : ℝ) :=
  optimal_cost

example : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ d : {n : ℕ // 2 ≤ n}, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    Q (.dim d.val) ε ≠ ⊤ ∧ D (.dim d.val) ε ≠ ⊤ ∧ 0 < ((D (.dim d.val) ε).toNat : ℝ) ∧
    a * ε^(1/6 : ℝ) ≤ ((Q (.dim d.val) ε).toNat : ℝ) / (D (.dim d.val) ε).toNat ∧
    ((Q (.dim d.val) ε).toNat : ℝ) / (D (.dim d.val) ε).toNat ≤ b * ε^(1/6 : ℝ) :=
  pointwise_ratio

example :
    (fun ε => ⨆ d : {n : ℕ // 2 ≤ n},
      ((Q (.dim d.val) ε).toNat : ℝ) / (D (.dim d.val) ε).toNat) =Θ[𝓝[>] (0 : ℝ)]
        fun ε => ε^(1/6 : ℝ) :=
  supremum_ratio

run_cmd do
  for n in [``Moderate.estimate, ``Precision.physical_costs, ``Precision.of_physical_costs,
      ``Precision.estimate, ``combine, ``of_experiments,
      ``UniformLower.cost, ``UniformLower.bounds, ``UniformLower.pointwise,
      ``UniformLower.supremum, ``uniform_lower, ``cost_lower, ``optimal_cost,
      ``pointwise_ratio, ``supremum_bounds, ``supremum_ratio] do
    Verification.checkTheorem n
