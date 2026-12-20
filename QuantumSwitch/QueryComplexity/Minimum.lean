import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Find

/-!
# Least query counts

Feasibility is a predicate on exact integer budgets. This formulation also
covers zero calls and does not assign a spurious zero to an impossible task.
-/

namespace QuantumSwitch
noncomputable section

open Classical in
def minimumCost (P : ℕ → Prop) : ℕ∞ :=
  if h : ∃ q, P q then (Nat.find h : ℕ∞) else ⊤

variable {P Q : ℕ → Prop} {m n : ℕ}

theorem minimumCost_le (hn : P n) : minimumCost P ≤ (n : ℕ∞) := by
  classical
  rw [minimumCost, dite_eq_left (show ∃ q, P q from ⟨n,hn⟩)]
  exact ENat.natCast_le_natCast.mpr (Nat.find_min' _ hn)

theorem minimumCost_attained (h : ∃ q, P q) :
    ∃ q, P q ∧ minimumCost P = (q : ℕ∞) := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, dite_eq_left h⟩

theorem minimumCost_top (h : ¬ ∃ q, P q) : minimumCost P = ⊤ := by
  rw [minimumCost, dite_eq_right h]

theorem minimumCost_le_iff :
    minimumCost P ≤ (n : ℕ∞) ↔ ∃ q, P q ∧ q ≤ n := by
  constructor
  · intro h
    by_cases hn : ∃ q, P q
    · obtain ⟨q, hq, he⟩ := minimumCost_attained hn
      exact ⟨q, hq, ENat.natCast_le_natCast.mp (he ▸ h)⟩
    · rw [minimumCost_top hn] at h
      exact (not_le_of_gt (ENat.natCast_lt_top n) h).elim
  · rintro ⟨q,hq,hqn⟩
    exact (minimumCost_le hq).trans (ENat.natCast_le_natCast.mpr hqn)

theorem le_minimumCost_iff :
    (m : ℕ∞) ≤ minimumCost P ↔ ∀ q, P q → m ≤ q := by
  constructor
  · intro h q hq
    exact ENat.natCast_le_natCast.mp (h.trans (minimumCost_le hq))
  · intro h
    by_cases hn : ∃ q, P q
    · obtain ⟨q,hq,he⟩ := minimumCost_attained hn
      rw [he]
      exact ENat.natCast_le_natCast.mpr (h q hq)
    · rw [minimumCost_top hn]
      exact le_top

theorem minimumCost_mono (h : ∀ q, P q → Q q) : minimumCost Q ≤ minimumCost P := by
  by_cases hn : ∃ q, P q
  · obtain ⟨q,hq,he⟩ := minimumCost_attained hn
    rw [he]
    exact minimumCost_le (h q hq)
  · rw [minimumCost_top hn]
    exact le_top

/-- A physical reduction taking a q-call realization to a (q+k)-call one. -/
theorem minimumCost_reduction (k : ℕ) (h : ∀ q, P q → Q (q + k)) :
    minimumCost Q ≤ minimumCost P + (k : ℕ∞) := by
  by_cases hn : ∃ q, P q
  · obtain ⟨q,hq,he⟩ := minimumCost_attained hn
    rw [he, ← ENat.natCast_add]
    exact minimumCost_le (h q hq)
  · rw [minimumCost_top hn]
    exact le_top

end
end QuantumSwitch
