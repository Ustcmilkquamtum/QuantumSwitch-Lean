import Accuracy.Optimal.Moderate.Machine

/-!
# Inputs and untouched positions in a chronological scan
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
open scoped Kronecker

namespace Ensemble

variable {k n : ℕ} [NeZero k] {X Y : Register} {M : Machine k n}
  {C : Comb (Wire k) X Y n} {E : Ensemble M C} {D : Fin n → Geometry k}
  {b : Base (Wire k) (Private k) n} {s t : Fin n} {v : State C}

theorem seed_total (M : Machine k n) (C : Comb (Wire k) X Y n) (v : State C) :
    (seed M C).total v = weight v := by
  simp [total,seed,weight,Fintype.sum_prod_type,ite_and,apply_ite (‖·‖),ite_pow]

theorem scan_selected (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k)
    (e : M.Event) (l : List (Fin n)) (i : (scan M C D l).Index) :
    ∀ s ∈ (scan M C D l).selected e i, s ∈ l := by
  induction l with
  | nil => simp [scan,seed]
  | cons t l ih =>
    revert i
    rw [scan]
    intro i
    dsimp only [advance] at i ⊢
    obtain ⟨j,f,r⟩ := i
    intro s hs
    simp only [submit] at hs
    split at hs
    · exact List.mem_cons.mpr ((Finset.mem_insert.mp hs).imp id (ih j s))
    · exact List.mem_cons.mpr (.inr (ih j s hs))

theorem scan_vacant (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k)
    (l : List (Fin n)) (ht : t ∉ l) (i : (scan M C D l).Index) (v : State C) :
    Vacant t ((scan M C D l).vector i v) := by
  induction l with
  | nil =>
    intro x hx a
    have h : x ≠ 0 := fun h => hx (congrFun h t)
    funext z
    simp [scan,seed,entry,h]
  | cons s l ih =>
    revert i
    rw [scan]
    intro i
    dsimp only [advance] at i ⊢
    obtain ⟨j,f,r⟩ := i
    have hs : t ≠ s := fun he => ht (List.mem_cons.mpr (.inl he))
    have hl : t ∉ l := fun ht' => ht (List.mem_cons.mpr (.inr ht'))
    exact ((ih hl j).readSlot hs (D s) f).stageX hs _

theorem scan_before (M : Machine k n) (D : Fin n → Geometry k) (l : List (Fin n))
    (ht : ∀ s ∈ l, s < t) (i : (scan M C D l).Index)
    (hv : v ∈ sector C (Fin k) (b.before t.val)) :
    Before b t ((scan M C D l).vector i v) := by
  induction l with
  | nil =>
    revert i
    rw [scan]
    intro i x a
    have he : entry ((seed M C).vector i v) x a = if x = 0 ∧ a = M.initial then v else 0 := by
      funext z
      by_cases h : x = 0 ∧ a = M.initial
      · rw [ite_eq_left h]
        exact ite_eq_left h
      · rw [ite_eq_right h]
        exact ite_eq_right h
    rw [he]
    split
    · exact hv
    · exact Submodule.zero_mem _
  | cons s l ih =>
    revert i
    rw [scan]
    intro i
    dsimp only [advance] at i ⊢
    obtain ⟨j,f,r⟩ := i
    have hs : s < t := ht s (by simp)
    have hl : ∀ u ∈ l, u < t := fun u hu => ht u (List.mem_cons_of_mem _ hu)
    exact ((ih hl j).readSlot hs (D s) f).stageX s _

def chronology (n : ℕ) : ℕ → List (Fin n)
  | 0 => []
  | m+1 => if h : m < n then ⟨m,h⟩ :: chronology n m else chronology n m

theorem mem_chronology (s : Fin n) (m : ℕ) :
    s ∈ chronology n m ↔ s.val < m := by
  induction m with
  | zero => simp [chronology]
  | succ m ih =>
    rw [chronology]
    split <;> simp only [List.mem_cons,ih,Fin.ext_iff] <;> omega

def run (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k) (m : ℕ) :=
  scan M C D (chronology n m)

theorem run_zero (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k) :
    run M C D 0 = seed M C := rfl

theorem run_succ (M : Machine k n) (C : Comb (Wire k) X Y n) (D : Fin n → Geometry k)
    {m : ℕ} (hm : m < n) :
    run M C D (m+1) = (run M C D m).advance ⟨m,hm⟩ (D ⟨m,hm⟩) := by
  simp only [run,chronology,dite_eq_left hm,scan]

end Ensemble


end QuantumSwitch.Accuracy.Optimal.Moderate
