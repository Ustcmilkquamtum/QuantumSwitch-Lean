import Accuracy.Optimal.Shared.Diagonal.Final

/-! # Uniform BA insertion bounds for actual captures -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared

theorem insertion_price {K : ℕ} [NeZero K] {B : ℝ} (_hB : 1 ≤ B) :
    Precision.InsertionPrice K B := by
  intro H hH
  refine ⟨Diagonal.rate K B H,Diagonal.rate_one K B H hH,0,?_⟩
  intro k q R _ _ _ S hB h C a P Q V W g g' hX
  rw [← hB]
  exact Diagonal.prices S C a h hH g g' hX

end QuantumSwitch.Accuracy.Optimal.Shared
