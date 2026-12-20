import Accuracy.Lower.Past.Selection
import Accuracy.Lower.Past.Group

/-!
# First-hit mass accounting simultaneously over all private flag histories
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse (Wave first first_sum P_proj)
open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)

variable {k n : ℕ} (A : Positions n) (ω : Pattern n) (s : Fin n)

theorem marked_count : (positions A replace ω).card ≤ count ω := by
  refine Finset.card_le_card fun i hi => ?_
  have he := (Finset.mem_filter.mp hi).2
  simp [atTimes,he,replace]

theorem marked_disjoint :
    Disjoint (positions A replace ω) (positions Aᶜ replace ω) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.mem_compl.mp (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hi).1

theorem through_mem (i : Fin n) (hi : i ≤ s) :
    i ∈ selection A (through s ω) ↔ i ∈ positions A replace ω := by
  rw [selection,positions,positions,Finset.mem_filter,Finset.mem_filter,splice,dite_eq_left hi]
  rfl

theorem through_earlier :
    earlier A (through s ω) = (positions Aᶜ replace ω).filter (· < s) := by
  ext i
  by_cases h : i < s
  · simp [earlier,through_mem _ _ _ _ h.le,h]
  · simp [earlier,h]

theorem through_hit {G : Type} (z : Back k G s) (v : Wave n (Fin k) G) :
    front z (first (positions A replace ω) Reverse.P v s) =
      hit k s (selection A (through s ω)) (front z v) :=
  front_hit z v (fun i hi => (through_mem A ω s i hi.le).symm)

theorem budget_stage {G : Type} [Fintype G] (v : Wave n (Fin k) G) :
    (∑ z : Back k G s, budget A (through s ω) (front z v)) =
      if s ∈ positions A replace ω then weight (first (positions A replace ω) Reverse.P v s)
      else 0 := by
  simp only [budget,through_mem A ω s s le_rfl,← through_hit A ω s,← Finset.ite_sum_zero,
    front_mass]

variable (C : Protocol k n)

theorem budget_total (v : Rare.Vector C) :
    ∑ i : Fin n, ∑ φ : I i → Flag, ∑ t : Tail C i, budget A φ (slice C i φ t v) ≤ weight v := by
  simp_rw [slice_regroup C _ (budget A)]
  rw [Finset.sum_comm,← wave_weight C v]
  refine Finset.sum_le_sum fun ψ _ => ?_
  simp only [budget_stage,← Finset.sum_filter]
  simpa using first_sum (positions A replace ψ) Reverse.P P_proj (wave C ψ v)

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
