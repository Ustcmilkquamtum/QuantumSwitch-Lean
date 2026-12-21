import Accuracy.Optimal.Moderate.Locality

/-! # Elementary matrix units in exposed private coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

variable {b : Base (Wire k) (Private k) n} {K : Oracle k}
  {u v : State C} {D : Fin n → Geometry k}

def unitEdit (C : Protocol k n) (j : Site n) (p : Pair k) : Flow.FamilyOp C :=
  fun A _ _ => (wire C A).symm.toLinearMap.comp
    ((cell j p.1 p.2).comp (wire C A).toLinearMap)

variable [Fintype A] [DecidableEq A]

theorem unit_wire (j : Site n) (p : Pair k) (U : Batch C A) :
    wire C A (unitEdit C j p A U) = cell j p.1 p.2 (wire C A U) :=
  (wire C A).apply_symm_apply _

theorem unit_first (t : Fin n) (p : Pair k) (U : Batch C A) (x : Pairs n k) (a : A) :
    entry (unitEdit C (stored t) p A U) x a = if (x t).1 = p.1 then
      entry U (update x t (p.2,(x t).2)) a else 0 := by
  funext ⟨r,h,y,c,d,b,o⟩
  let z := unpair (fun i : Option (Fin n) => i.elim (r,o) x)
  have he : atPair (update z (stored t) p.2) = update x t (p.2,(x t).2) := by
    funext j
    by_cases h : j = t
    · subst j
      rw [update_self]
      simp only [atPair,update_self,update_of_ne (show half t ≠ stored t by simp [half,stored])]
      rfl
    · rw [update_of_ne h]
      simp only [atPair,update_of_ne (show stored j ≠ stored t by simp [stored,h]),
        update_of_ne (show half j ≠ stored t by simp [half,stored])]
      rfl
  change cell (stored t) p.1 p.2 (wire C A U) (z,a,h,y,c,d,b) = _
  rw [cell_apply]
  simp only [wire,wave_apply,he,
    update_of_ne (show ref ≠ stored t by simp [ref,stored]),
    update_of_ne (show target ≠ stored t by simp [target,stored]),ite_apply]
  rfl

theorem unit_second (t : Fin n) (p : Pair k) (U : Batch C A) (x : Pairs n k) (a : A) :
    entry (unitEdit C (half t) p A U) x a = if (x t).2 = p.1 then
      entry U (update x t ((x t).1,p.2)) a else 0 := by
  funext ⟨r,h,y,c,d,b,o⟩
  let z := unpair (fun i : Option (Fin n) => i.elim (r,o) x)
  have he : atPair (update z (half t) p.2) = update x t ((x t).1,p.2) := by
    funext j
    by_cases h : j = t
    · subst j
      rw [update_self]
      simp only [atPair,update_self,update_of_ne (show stored t ≠ half t by simp [half,stored])]
      rfl
    · rw [update_of_ne h]
      simp only [atPair,update_of_ne (show half j ≠ half t by simp [half,h]),
        update_of_ne (show stored j ≠ half t by simp [half,stored])]
      rfl
  change cell (half t) p.1 p.2 (wire C A U) (z,a,h,y,c,d,b) = _
  rw [cell_apply]
  simp only [wire,wave_apply,he,
    update_of_ne (show ref ≠ half t by simp [ref,half]),
    update_of_ne (show target ≠ half t by simp [target,half]),ite_apply]
  rfl

theorem unit_ref (p : Pair k) (U : Batch C A) (x : Pairs n k) (a : A) :
    entry (unitEdit C ref p A U) x a = changeRef C (Matrix.single p.1 p.2 1) (entry U x a) := by
  funext ⟨r,h,y,c,d,b,o⟩
  let z := unpair (fun i : Option (Fin n) => i.elim (r,o) x)
  have he : atPair (update z ref p.2) = x := by
    funext j
    simp only [atPair,update_of_ne (show half j ≠ ref by simp [half,ref]),
      update_of_ne (show stored j ≠ ref by simp [stored,ref])]
    rfl
  change cell ref p.1 p.2 (wire C A U) (z,a,h,y,c,d,b) = _
  rw [cell_apply]
  simp only [show z ref = r from rfl,wire,wave_apply,he,update_self,
    update_of_ne (show target ≠ (ref : Site n) by simp [target,ref])]
  by_cases h' : r = p.1
  · simp [changeRef,Matrix.single_apply,h',ite_mul]; rfl
  · simp [changeRef,Matrix.single_apply,h',Ne.symm h',ite_mul]

theorem Twins.unit {U V : Batch C A} (h : Twins b s K U V)
    {j : Site n} (hj : j ≠ target) (p : Pair k) :
    Twins b s K (unitEdit C j p A U) (unitEdit C j p A V) := by
  intro x a
  rcases j with (_|t)|(_|t)
  · rw [show (Sum.inl none : Site n) = ref from rfl,unit_ref,unit_ref]
    exact replacement_reference (h x a) _
  · rw [show (Sum.inl (some t) : Site n) = stored t from rfl,unit_first,unit_first]
    split
    · exact h _ _
    · exact Submodule.zero_mem _
  · exact (hj rfl).elim
  · rw [show (Sum.inr (some t) : Site n) = half t from rfl,unit_second,unit_second]
    split
    · exact h _ _
    · exact Submodule.zero_mem _

end QuantumSwitch.Accuracy.Optimal.Moderate
