import Accuracy.Optimal.Shared.Dark.Cost
import Accuracy.Optimal.Precision.DarkCost

/-! # Paid non-star B derivatives on the actual adaptive schedule -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared

theorem dark_cost (K : ℕ) [NeZero K] : Precision.DarkCost K := by
  refine ⟨8,by norm_num,?_⟩
  intro k _ q _ C X _ _ S p G O z _ _ _ c d h P _
  have he := Dark.cost G O c d p S h P
  rw [show (4 : ℝ) * ↑(2*q) * k = 8 * q * k by push_cast; ring] at he
  exact he

end QuantumSwitch.Accuracy.Optimal.Shared
