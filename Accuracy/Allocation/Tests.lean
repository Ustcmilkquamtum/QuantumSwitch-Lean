import Accuracy.Allocation.Signals

/-! # Tester estimates at the marked calls -/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}

structure Tests (C : Layout I T) (Q : SlotsMap I T H) (Z : CMatrix (Pair I))
    (N : ℕ) (p ε B : ℝ) : Prop where
  data : ∀ c, ∑ j, mass (a C Q c j) ≤ B
  residual : ∀ b₀ c, ∑ j, mass (inserted C Q b₀ c j -
    predicted C p b₀ c (a C Q c j) (b C Q c j) (g C Q c j)) ≤ B * N * ε
  opened : ∀ c, ∑ j, mass (h C Q c j - shared (g C Q c j)) ≤ B * N * ε
  outside : ∀ c, ∑ j, mass (Allocation.opened C Q c j -
    restricted C c (Allocation.opened C Q c j)) ≤ B * N * ε
  replace : ∑ j, mass (replacement C Q 0 j - flipped (replacement C Q 1 j)) ≤ B * N * ε
  response : traceNorm (Allocation.response C Q -
    ((p : ℂ) / Fintype.card (Pair I)) • Zᵀ) ≤ B * ((N : ℝ)^2 * ε + N * Real.sqrt ε)

end QuantumSwitch.Accuracy.Allocation
