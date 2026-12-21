import Accuracy.Optimal.Consequences
import Accuracy.Optimal.Moderate.Result
import Accuracy.Optimal.Precision.Result

/-! # Draft 3, Theorem S5.5 and Corollary S6.1

The first theorem quantifies over the circuit before minimizing the cost.
The next two recover the minimum in the extended natural numbers and as
a finite real quantity. The ratio is bounded in every dimension.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal

open Separation TwoSided Asymptotics
open scoped Topology

theorem uniform_lower : UniformLower :=
  of_experiments Moderate.estimate Precision.estimate

theorem cost_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      (⌈c * (d : ℝ)^2 / ε^(1/3 : ℝ)⌉₊ : ℕ∞) ≤ Q (.dim d) ε :=
  uniform_lower.cost

theorem optimal_cost :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      Q (target d) ε ≠ ⊤ ∧
      b * (d.val : ℝ)^2 / ε^(1/3 : ℝ) ≤ sw d ε ∧
      sw d ε ≤ C * (d.val : ℝ)^2 / ε^(1/3 : ℝ) := by
  obtain ⟨b,hb,h⟩ := uniform_lower.bounds
  exact ⟨b,uniformConstant,hb,uniformConstant_pos,h⟩

theorem pointwise_ratio :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      Q (target d) ε ≠ ⊤ ∧ D (target d) ε ≠ ⊤ ∧ 0 < dil d ε ∧
      a * ε^(1/6 : ℝ) ≤ sw d ε / dil d ε ∧ sw d ε / dil d ε ≤ b * ε^(1/6 : ℝ) :=
  uniform_lower.pointwise

theorem supremum_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      BddAbove (Set.range (fun d : Dimension => sw d ε / dil d ε)) ∧
      a * ε^(1/6 : ℝ) ≤ ratio ε ∧ ratio ε ≤ b * ε^(1/6 : ℝ) := by
  obtain ⟨a,_,ha,_,hl⟩ := pointwise_ratio
  obtain ⟨b,hb,hu⟩ := ratio_bound
  refine ⟨a,b,ha,hb,?_⟩
  intro ε hε he
  obtain ⟨h,_,h'⟩ := hu ε hε he
  let d : Dimension := ⟨2,le_rfl⟩
  exact ⟨h,(hl d ε hε he).2.2.2.1.trans (le_ciSup h d),h'⟩

theorem supremum_ratio :
    ratio =Θ[𝓝[>] (0 : ℝ)] fun ε => ε^(1/6 : ℝ) :=
  uniform_lower.supremum

end QuantumSwitch.Accuracy.Optimal
