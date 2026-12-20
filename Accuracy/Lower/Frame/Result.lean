import Paper.Lower.Quadratic
import Accuracy.Lower.Frame.GaussianLaw

/-! # S5.2. The output-frame bound with all inputs discharged -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

theorem fixed_quarter : FixedQuarter :=
  Paper.Lower.quadratic (ε := 1/4) (by norm_num) (by norm_num)

theorem cubic_bound : CubicResult := cubic_of_fixed fixed_quarter

theorem frame_bound : PowerResult := power_of_fixed fixed_quarter

theorem frame_cost :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 →
      (⌈c * max ((d : ℝ)^2) ((d : ℝ)^(4/3 : ℝ) * ε^(-1/3 : ℝ))⌉₊ : ℕ∞) ≤ QuantumSwitch.Q (.dim d) ε := by
  obtain ⟨c,hc,h⟩ := frame_bound
  refine ⟨c,hc,?_⟩
  intro d hd ε hε hu
  apply le_minimumCost_iff.mpr
  rintro _ ⟨M,N,rfl,C,hs⟩
  exact Nat.ceil_le.mpr (h d hd ε hε hu C hs)

end QuantumSwitch.Accuracy.Lower.Frame
