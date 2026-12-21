import Accuracy.Optimal.Moderate.SimpleMachine

/-! # Identifying a flag pattern in the chronological private instrument -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function
variable {n k : ℕ} [NeZero k] {C : Protocol k n}
  {D : Fin n → Geometry k} {s t : Fin n} {c : Pattern n}

namespace Ensemble

def Traces (E : Ensemble (coin k n) C) (i : E.Index) (c : Pattern n)
    (D : Fin n → Geometry k) (l : List (Fin n)) : Prop :=
  (∀ e t, t ∈ E.selected (coinEvent e) i ↔ t ∈ l ∧ e (c t) = true) ∧
  (∀ v x, (∀ s, s ∉ l → x s = 0) →
    entry (E.vector i v) x () = act C (coinPart D c x l) v)

theorem traces_exist (C : Protocol k n) (c : Pattern n) (D : Fin n → Geometry k)
    {l : List (Fin n)} (hl : l.Nodup) :
    ∃ i, (scan (coin k n) C D l).Traces i c D l := by
  induction l with
  | nil =>
    rw [scan]
    refine ⟨(),fun e t => ?_,fun v x hx => ?_⟩
    · simp
    have h : x = 0 := funext fun s => hx s (by simp)
    subst x
    have he : coinPart D c 0 [] = fun _ => 1 := by funext s; simp [coinPart]
    rw [he,act_one]
    funext z
    simp [entry,coin]
  | cons s l ih =>
    rw [scan]
    obtain ⟨hs,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨i,hi,hv⟩ := ih hl
    refine ⟨⟨i,(c s).2,(c s).1⟩,fun e t => ?_,fun v x hx => ?_⟩
    · change t ∈ submit (e (c s)) s
        ((scan (coin k n) C D l).selected (coinEvent e) i) ↔ _
      by_cases hc : e (c s) = true <;> by_cases ht : t = s
      all_goals simp [submit,hc,ht,hi,hs]
    · change entry (stageX s (bell 2 • (1 : CMatrix (Fin k × Unit)))
        (readSlot C s (D s) (c s).2 ((scan (coin k n) C D l).vector i v))) x () = _
      have he (t : Fin n) (ht : t ∉ l) : update x s 0 t = 0 := by
        by_cases h : t = s
        · subst t; rw [update_self]
        rw [update_of_ne h,hx t (by simp [h,ht])]
      rw [coin_read D c s x,hv v _ he,act_record,coinPart_cons hs]

theorem nodup_chronology (n m : ℕ) : (chronology n m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [chronology]
    split
    · exact List.nodup_cons.mpr ⟨by simp [mem_chronology],ih⟩
    · exact ih

abbrev ledger (C : Protocol k n) (D : Fin n → Geometry k) :=
  run (coin k n) C D n

def recordAt (C : Protocol k n) (D : Fin n → Geometry k) (c : Pattern n) :
    (ledger C D).Index :=
  (traces_exist C c D (nodup_chronology n n)).choose

theorem recordAt_traces (C : Protocol k n) (D : Fin n → Geometry k) (c : Pattern n) :
    (ledger C D).Traces (recordAt C D c) c D (chronology n n) :=
  (traces_exist C c D (nodup_chronology n n)).choose_spec

theorem recordAt_selected (C : Protocol k n) (D : Fin n → Geometry k) (c : Pattern n)
    (t : Fin n) (e : Colour) :
    t ∈ (ledger C D).selected (coinEvent (fun f => decide (f = e))) (recordAt C D c) ↔ c t = e := by
  simp only [(recordAt_traces C D c).1,mem_chronology,and_iff_right t.isLt,decide_eq_true_eq]

theorem recordAt_injective (C : Protocol k n) (D : Fin n → Geometry k) :
    Injective (recordAt C D) := by
  intro c c' h
  funext t
  rw [← recordAt_selected C D,h,recordAt_selected]

theorem recordAt_entry (v : State C) (D : Fin n → Geometry k) (c : Pattern n) (x : Pairs n k) :
    entry ((ledger C D).vector (recordAt C D c) v) x () = act C (coinMap D c x) v := by
  have h (s : Fin n) : s ∈ chronology n n := (mem_chronology _ _).mpr s.isLt
  have he : coinPart D c x (chronology n n) = coinMap D c x := by
    funext s
    simp [coinPart,h]
  rw [(recordAt_traces C D c).2 v x (fun s hs => (hs (h s)).elim),he]

theorem recordAt_eligible (C : Protocol k n) (D : Fin n → Geometry k)
    (c : Pattern n) (a d : Bit) :
    bandAt c a d ⊆ (ledger C D).eligible d (recordAt C D c) := by
  intro t ht
  let e := fun f : Colour => decide (f.2 = (true, Sum.inl d))
  change t ∈ (ledger C D).selected (coinEvent e) (recordAt C D c)
  rw [(recordAt_traces C D c).1,mem_chronology,(mem_bandAt _ _ _ _).mp ht]
  exact ⟨t.isLt,decide_eq_true rfl⟩

end Ensemble

end QuantumSwitch.Accuracy.Optimal.Moderate
