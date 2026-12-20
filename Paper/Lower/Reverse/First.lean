import Paper.Lower.Reverse.Projection

/-!
# Chronological first-success decomposition for noncommuting tests
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {X : Type} (A : Finset (Fin n)) (U : Fin n → Module.End ℂ (X → ℂ))

/-- The amplitude that has failed every scheduled test strictly before time m. -/
def survive (v : X → ℂ) : ℕ → X → ℂ
  | 0 => v
  | m+1 =>
    if h : m < n then
      if (⟨m,h⟩ : Fin n) ∈ A then
        survive v m - U ⟨m,h⟩ (survive v m)
      else survive v m
    else survive v m

def first (v : X → ℂ) (p : Fin n) := U p (survive A U v p.val)

theorem survive_next (v : X → ℂ) (p : Fin n) :
    survive A U v (p.val+1) =
      if p ∈ A then survive A U v p.val - first A U v p else survive A U v p.val := by
  rw [survive, dite_eq_left p.isLt]
  rfl

theorem filter_next (p : Fin n) :
    A.filter (fun j => j.val < p.val+1) =
      if p ∈ A then insert p (A.filter (· < p)) else A.filter (· < p) := by
  ext j
  by_cases h : p ∈ A
  · simp only [ite_eq_left h, Finset.mem_filter, Finset.mem_insert]
    have he : j.val < p.val+1 ↔ j = p ∨ j < p := by omega
    rw [he]
    grind
  · simp only [ite_eq_right h, Finset.mem_filter]
    have he : j.val < p.val+1 ↔ j = p ∨ j < p := by omega
    rw [he]
    grind

theorem survive_eq (v : X → ℂ) {m : ℕ} (hm : m ≤ n) :
    survive A U v m + ∑ j ∈ A.filter (fun j => j.val < m), first A U v j = v := by
  induction m with
  | zero => simp [survive]
  | succ m ih =>
    let p : Fin n := ⟨m,hm⟩
    change survive A U v (p.val+1) +
      ∑ j ∈ A.filter (fun j => j.val < p.val+1), first A U v j = v
    rw [survive_next, filter_next]
    split
    · rw [Finset.sum_insert (by simp), ← add_assoc, sub_add_cancel]
      exact ih (Nat.le_of_succ_le hm)
    · exact ih (Nat.le_of_succ_le hm)

theorem split_first (v : X → ℂ) (p : Fin n) :
    U p v = first A U v p + ∑ j ∈ A.filter (· < p), U p (first A U v j) := by
  have he := congrArg (U p) (survive_eq A U v p.isLt.le)
  rw [map_add, map_sum] at he
  exact he.symm

theorem first_linear (D : Module.End ℂ (X → ℂ))
    (hD : ∀ j ∈ A, ∀ v, D (U j v) = U j (D v)) (v : X → ℂ)
    {p : Fin n} (hp : p ∈ A) : D (first A U v p) = first A U (D v) p := by
  have hh (m : ℕ) (hm : m ≤ n) : D (survive A U v m) = survive A U (D v) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      let j : Fin n := ⟨m,hm⟩
      change D (survive A U v (j.val+1)) = survive A U (D v) (j.val+1)
      rw [survive_next, survive_next]
      split
      · rename_i hj
        rw [map_sub, first, first, hD j hj]
        have hk : D (survive A U v j.val) = survive A U (D v) j.val := ih (Nat.le_of_succ_le hm)
        rw [hk]
      · exact ih (Nat.le_of_succ_le hm)
  rw [first, hD p hp, hh _ p.isLt.le, first]

variable [Fintype X] (hU : ∀ p, Projector (U p))

include hU

theorem first_fixed (v : X → ℂ) (p : Fin n) :
    U p (first A U v p) = first A U v p :=
  (hU p).square _

theorem survive_losses (v : X → ℂ) {m : ℕ} (hm : m ≤ n) :
    weight (survive A U v m) +
      ∑ j ∈ A.filter (fun j => j.val < m), weight (first A U v j) = weight v := by
  induction m with
  | zero => simp [survive]
  | succ m ih =>
    let p : Fin n := ⟨m,hm⟩
    change weight (survive A U v (p.val+1)) +
      ∑ j ∈ A.filter (fun j => j.val < p.val+1), weight (first A U v j) = weight v
    rw [survive_next, filter_next]
    split
    · rw [Finset.sum_insert (by simp), ← add_assoc, add_comm (weight _), first,
        (hU p).losses]
      exact ih (Nat.le_of_succ_le hm)
    · exact ih (Nat.le_of_succ_le hm)

theorem first_sum (v : X → ℂ) :
    ∑ p ∈ A, weight (first A U v p) ≤ weight v := by
  have hh := survive_losses A U hU v (le_refl n)
  rw [Finset.filter_true_of_mem (fun p _ => p.isLt)] at hh
  exact (le_add_of_nonneg_left (weight_nonneg _)).trans_eq hh

theorem first_linear_sum (D : Module.End ℂ (X → ℂ))
    (hD : ∀ j ∈ A, ∀ v, D (U j v) = U j (D v)) (v : X → ℂ) :
    ∑ p ∈ A, weight (D (first A U v p)) ≤ weight (D v) := by
  refine le_trans ?_ (first_sum A U hU (D v))
  exact le_of_eq (Finset.sum_congr rfl fun p hp => congrArg weight (first_linear A U D hD v hp))

end

end QuantumSwitch.Paper.Lower.Reverse
