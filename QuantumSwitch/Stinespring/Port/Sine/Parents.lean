import QuantumSwitch.Stinespring.Port.Sine.Diagrams

/-!
# Identifying all parents of a supported diagram

Whenever the amplitude is nonzero, each row has a removable box. Its
removal gives the corresponding backward translate. Distinct rows give
distinct parent diagrams, including when two consecutive rows become
equal after a removal.
-/

namespace QuantumSwitch.Port.Sine

open Young Finset

noncomputable section

variable {d L : ℕ}

theorem row_bound {y : Config d L} {a b : ℕ} (h : (a,b) ∈ shape y) : a < d :=
  (YoungDiagram.mem_iff_lt_colLen.mp h).trans_le
    (((shape y).colLen_anti 0 b (Nat.zero_le b)).trans (height_le y))

theorem shift_len {y : Config d L} {i : Fin d} (h : amp (shift L i y) ≠ 0) :
    len (shift L i y) i = len y i + 1 := by
  have hi := amp_nonzero h i
  rw [shift_apply, ite_eq_left rfl] at hi
  have hk : (y i).val+1 < L+1 := by
    by_contra! he
    have hl : y i = Fin.last L := Fin.ext (by rw [Fin.val_last]; omega)
    exact hi (by rw [hl, Fin.last_add_one])
  rw [len, shift_apply, ite_eq_left rfl, Fin.val_add_one_of_lt' hk, len, Nat.add_assoc]

theorem shift_other (y : Config d L) {i j : Fin d} (h : j ≠ i) :
    len (shift L i y) j = len y j := by
  simp [len, shift_apply, h]

theorem shift_adds {y : Config d L} {i : Fin d} (h : amp (shift L i y) ≠ 0) :
    Adds (shape y) (shape (shift L i y)) (i.val, len y i) := by
  constructor
  · rw [YoungDiagram.mem_iff_lt_rowLen, row]
    exact lt_irrefl _
  ext ⟨a,b⟩
  rw [Finset.mem_insert, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  by_cases ha : a < d
  · let j : Fin d := ⟨a,ha⟩
    change (j.val,b) ∈ shape (shift L i y) ↔ (j.val,b) = (i.val,len y i) ∨ (j.val,b) ∈ shape y
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, row, row, Prod.mk.injEq]
    by_cases hj : j = i
    · rw [hj, shift_len h]
      omega
    · rw [shift_other y hj]
      exact ⟨Or.inr, fun e => e.resolve_left (fun eq => hj (Fin.ext eq.1))⟩
  · exact iff_of_false (fun hm => ha (row_bound hm))
      (fun hm => hm.elim (fun e => ha ((Prod.mk.inj e).1.symm ▸ i.isLt)) fun e => ha (row_bound e))

theorem parent {z : Config d L} (hz : amp z ≠ 0) (i : Fin d) :
    Adds (shape ((shift L i).symm z)) (shape z) (i.val,len ((shift L i).symm z) i) := by
  have h : amp (shift L i ((shift L i).symm z)) ≠ 0 := by simpa using hz
  simpa using shift_adds h

theorem parent_unique {z : Config d L} (hz : amp z ≠ 0) {i j : Fin d}
    (h : shape ((shift L i).symm z) = shape ((shift L j).symm z)) : i = j := by
  by_contra hne
  have he := injective_shape h
  have h' : amp (shift L i ((shift L i).symm z)) ≠ 0 := by simpa using hz
  have ht := shift_len h'
  rw [Equiv.apply_symm_apply, he] at ht
  have hu := shift_other ((shift L j).symm z) hne
  rw [Equiv.apply_symm_apply] at hu
  omega

theorem exists_parent {z : Config d L} (hz : amp z ≠ 0) {μ : YoungDiagram}
    (h : Branch μ (shape z)) : ∃ i, shape ((shift L i).symm z) = μ := by
  obtain ⟨⟨a,b⟩,ha⟩ := h
  let i : Fin d := ⟨a,row_bound ha.cell⟩
  have hnext : (a,b+1) ∉ shape z := by
    intro hh
    rw [← YoungDiagram.mem_cells, ha.2, Finset.mem_insert, YoungDiagram.mem_cells] at hh
    have hμ : (a,b+1) ∈ μ := hh.resolve_left (by simp)
    exact ha.1 (μ.up_left_mem le_rfl (Nat.le_succ _) hμ)
  have hb : b < len z i := by rw [← row]; exact YoungDiagram.mem_iff_lt_rowLen.mp ha.cell
  have hb' : ¬ b+1 < len z i := by
    rw [← row]
    exact fun e => hnext (YoungDiagram.mem_iff_lt_rowLen.mpr e)
  have hs : amp (shift L i ((shift L i).symm z)) ≠ 0 := by simpa using hz
  have hk := shift_len hs
  rw [Equiv.apply_symm_apply] at hk
  have he : len ((shift L i).symm z) i = b := by omega
  have hparent := parent hz i
  rw [he] at hparent
  refine ⟨i,YoungDiagram.ext ?_⟩
  have e := congrArg (fun s : Finset (ℕ × ℕ) => s.erase (a,b)) (hparent.2.symm.trans ha.2)
  exact (Finset.erase_insert hparent.1).symm.trans (e.trans (Finset.erase_insert ha.1))

end

end QuantumSwitch.Port.Sine
