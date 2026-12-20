import Accuracy.Lower.Rare.Quartic
import Accuracy.Lower.Frame.Result

/-! # S5.3. The lower bound from two rare activations -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

theorem quartic_bound : QuarticResult := quartic_of_cubic Frame.cubic_bound

theorem rare_bound : PowerResult := quartic_bound.power

theorem rare_cost :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 →
      (⌈c * (d : ℝ)^2 * ε^(-1/4 : ℝ)⌉₊ : ℕ∞) ≤ QuantumSwitch.Q (.dim d) ε := by
  obtain ⟨c,hc,h⟩ := rare_bound
  refine ⟨c,hc,?_⟩
  intro d hd ε hε hu
  apply le_minimumCost_iff.mpr
  rintro _ ⟨M,N,rfl,C,hs⟩
  exact Nat.ceil_le.mpr (h d hd ε hε hu C hs)

end QuantumSwitch.Accuracy.Lower.Rare
