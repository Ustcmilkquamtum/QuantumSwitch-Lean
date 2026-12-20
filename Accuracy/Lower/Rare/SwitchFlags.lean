import Accuracy.Lower.Rare.PerPattern

/-!
# The flag bijection for fixed physical positions

Changing the two chosen flags to replacement is a bijection onto the
corresponding replacement event. It preserves the total number of active
calls, even at the count threshold.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Finset
open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)
open QuantumSwitch.Paper.Lower.Pattern (pair pair_other pair_right)

variable {n m : ℕ}

def toggle (f : Flag) : Flag := f.map Bool.not

theorem toggle_self (f : Flag) : toggle (toggle f) = f := by
  cases f <;> simp [toggle]

theorem toggle_replace (f : Flag) : toggle f = replace ↔ f = clean := by
  cases f <;> simp [toggle,replace,clean]

theorem toggle_active (f : Flag) : (toggle f).isSome = f.isSome := by
  cases f <;> rfl

def changed (s t : Fin n) (ω : Pattern n) : Pattern n :=
  fun i => if i = s ∨ i = t then toggle (ω i) else ω i

def changeEquiv (s t : Fin n) : Equiv.Perm (Pattern n) :=
  Function.Involutive.toPerm (changed s t) (by
    intro ω
    funext i
    simp only [changed]
    split <;> simp [toggle_self])

theorem count_changed (s t : Fin n) (ω : Pattern n) :
    count (changed s t ω) = count ω := by
  have h (i : Fin n) : (changed s t ω i).isSome = (ω i).isSome := by
    unfold changed
    split <;> simp [toggle_active]
  simp only [count,atTimes,h]

theorem changed_clean (s t : Fin n) (ω : Pattern n) (hs : ω s = clean) (ht : ω t = clean) :
    changed s t ω = switched ω s t := by
  funext i
  unfold switched
  by_cases hi : i = s
  · subst i
    simp [changed,hs,(toggle_replace _).mpr rfl]
  by_cases hj : i = t
  · subst i
    simp [changed,ht,(toggle_replace _).mpr rfl,pair,hi]
  simp [changed,hi,hj,pair_other hi hj]

theorem sum_positions (D E : Positions n) (f : Flag) (m : ℕ)
    (v : Pattern n → Fin n → Fin n → ℝ) :
    (∑ ω, if count ω ≤ m then
      ∑ s ∈ positions D f ω, ∑ t ∈ positions E f ω, v ω s t else 0) =
    ∑ s ∈ D, ∑ t ∈ E, ∑ ω, if count ω ≤ m ∧ ω s = f ∧ ω t = f then v ω s t else 0 := by
  have he (ω : Pattern n) :
      (if count ω ≤ m then ∑ s ∈ positions D f ω, ∑ t ∈ positions E f ω, v ω s t else 0) =
        ∑ s ∈ D, ∑ t ∈ E, if count ω ≤ m ∧ ω s = f ∧ ω t = f then v ω s t else 0 := by
    by_cases hm : count ω ≤ m
    · rw [ite_eq_left hm,positions,Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : ω s = f <;> simp [positions,Finset.sum_filter,hm,hs]
    · simp [hm]
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem switch_sum (D E : Positions n) (m : ℕ)
    (v : Pattern n → Fin n → Fin n → ℝ) :
    (∑ ω, if count ω ≤ m then
      ∑ s ∈ positions D clean ω, ∑ t ∈ positions E clean ω, v (switched ω s t) s t else 0) =
    ∑ ω, if count ω ≤ m then
      ∑ s ∈ positions D replace ω, ∑ t ∈ positions E replace ω, v ω s t else 0 := by
  rw [sum_positions D E clean m (fun ω s t => v (switched ω s t) s t),sum_positions]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (changeEquiv s t)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have he : changeEquiv s t ω = changed s t ω := rfl
  have hs : changed s t ω s = replace ↔ ω s = clean := by simp [changed,toggle_replace]
  have ht : changed s t ω t = replace ↔ ω t = clean := by simp [changed,toggle_replace]
  simp only [he,count_changed,hs,ht]
  split
  · rename_i h
    rw [changed_clean s t ω h.2.1 h.2.2]
  rfl

end QuantumSwitch.Accuracy.Lower.Rare
