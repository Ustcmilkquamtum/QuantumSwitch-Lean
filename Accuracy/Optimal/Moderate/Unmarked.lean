import Accuracy.Optimal.Moderate.WireOps

/-! # Unmarked positions in a two-position test -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}

variable [NeZero k]

theorem read_stage_comm [Fintype A] (h : s ≠ t) (D : Geometry k) (f : Flag)
    (M : Matrix (Fin k × B) (Fin k × A) ℂ) (u : Batch C A) :
    readSlot C s D f (stageX t M u) = stageX t M (readSlot C s D f u) := by
  funext ⟨x,a,z⟩
  change entry (readSlot _ _ _ _ _) x a z = entry (stageX _ _ _) x a z
  simp only [readSlot_entry,stageX_entry,map_sum,map_smul,update_of_ne h,update_of_ne h.symm,
    update_comm h]

theorem read_read_comm (h : s ≠ t) (D E : Geometry k) (f g : Flag) (u : Batch C A) :
    readSlot C s D f (readSlot C t E g u) = readSlot C t E g (readSlot C s D f u) := by
  funext ⟨x,a,z⟩
  change entry (readSlot _ _ _ _ _) x a z = entry (readSlot _ _ _ _ _) x a z
  simp only [readSlot_entry,update_of_ne h,update_of_ne h.symm,update_comm h]
  exact congrFun (recordOp_touch h _ _ _) z

def blank (i : Fin n) : Module.End ℂ (Wave n (Fin k) G) where
  toFun v z := if atPair z.1 i = 0 then v z else 0
  map_add' u v := by funext z; by_cases h : atPair z.1 i = 0 <;> simp [h]
  map_smul' a u := by funext z; by_cases h : atPair z.1 i = 0 <;> simp [h]

theorem blank_local (i : Fin n) : LocalAt i (blank (k := k) (G := G) i) := by
  intro j hs ht a b v
  funext ⟨x,g⟩
  have he : atPair (update x j b) i = atPair x i := by simp [atPair,hs.symm,ht.symm]
  by_cases hj : x j = a <;> simp [blank,cell_apply,he,hj]

theorem vacant_iff (i : Fin n) (u : Batch C A) :
    Vacant i u ↔ blank i (wire C A u) = wire C A u := by
  constructor
  · intro h
    funext ⟨x,a,z,w,c,d,b⟩
    by_cases he : atPair x i = 0
    · simp [blank,he]
    · exact (ite_eq_right he).trans
        (congrFun (h (atPair x) he a) (x ref,z,w,c,d,b,x target)).symm
  · intro h x hx a
    funext ⟨r,z,w,c,d,b,o⟩
    let p : Sheets n k (A × Space C (Private k) (Fin k)) := (x,a,r,z,w,c,d,b,o)
    let e := waveLayout (n := n) (organize C A)
    have he : atPair (e.symm p).1 = x := congrArg Prod.fst (e.apply_symm_apply p)
    have hg := congrFun h (e.symm p)
    change (if atPair (e.symm p).1 i = 0 then u (e (e.symm p)) else 0) = u (e (e.symm p)) at hg
    rw [he,ite_eq_right hx,e.apply_symm_apply] at hg
    exact hg.symm

theorem Vacant.three {u : Batch C A} (hu : Vacant i u) (ht : t ≠ i) (hs : s ≠ i) :
    Vacant i (Moderate.three C t s u) := by
  rw [vacant_iff,Moderate.three,LinearEquiv.apply_symm_apply,
    (blank_local i).triple ht hs,(vacant_iff i u).mp hu]


end QuantumSwitch.Accuracy.Optimal.Moderate
