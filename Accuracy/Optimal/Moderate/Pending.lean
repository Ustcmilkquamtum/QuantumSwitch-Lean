import Accuracy.Optimal.Moderate.Unmarked

/-!
# Reading two selected positions in advance

The statistic at a prefix already includes the desired private filters
at its two endpoints. Processing a different position commutes with
these filters. At an endpoint the actual selected outcome takes over.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}

variable [NeZero k] {m : ℕ} {D : Fin n → Geometry k}

def awaitSlot (D : Fin n → Geometry k) (m : ℕ) (s : Fin n) (d : Bit) (u : Batch C A) :=
  if m ≤ s.val then readSlot C s (D s) (true,.inl d) u else u

def prepare (D : Fin n → Geometry k) (m : ℕ) (t s : Fin n) (u : Batch C A) :=
  awaitSlot D m t 0 (awaitSlot D m s 1 u)

theorem prepare_end (D : Fin n → Geometry k) (t s : Fin n) (u : Batch C A) :
    prepare D n t s u = u := by
  simp [prepare,awaitSlot,not_le.mpr t.isLt,not_le.mpr s.isLt]

theorem prepare_start (D : Fin n → Geometry k) (t s : Fin n) (u : Batch C A) :
    prepare D 0 t s u =
      readSlot C t (D t) (true,.inl 0) (readSlot C s (D s) (true,.inl 1) u) := by
  simp [prepare,awaitSlot]

theorem await_stage [Fintype A] (D : Fin n → Geometry k) (hi : i.val < m)
    (s : Fin n) (d : Bit) (M : Matrix (Fin k × B) (Fin k × A) ℂ) (u : Batch C A) :
    awaitSlot D m s d (stageX i M u) = stageX i M (awaitSlot D m s d u) := by
  unfold awaitSlot
  split
  · exact read_stage_comm (by omega) _ _ _ _
  · rfl

theorem prepare_stage [Fintype A] (D : Fin n → Geometry k) (hi : i.val < m)
    (t s : Fin n) (M : Matrix (Fin k × B) (Fin k × A) ℂ) (u : Batch C A) :
    prepare D m t s (stageX i M u) = stageX i M (prepare D m t s u) := by
  rw [prepare,await_stage D hi,await_stage D hi]
  rfl

theorem await_comm (D : Fin n → Geometry k) (hs : s ≠ i) (d : Bit)
    (f : Flag) (u : Batch C A) :
    awaitSlot D (i.val+1) s d (readSlot C i (D i) f u) =
      readSlot C i (D i) f (awaitSlot D i.val s d u) := by
  have he : (i.val + 1 ≤ s.val) ↔ i.val ≤ s.val := by omega
  simp only [awaitSlot,he]
  split
  · exact read_read_comm hs _ _ _ _ _
  · rfl

theorem prepare_comm (D : Fin n → Geometry k) (ht : t ≠ i) (hs : s ≠ i)
    (f : Flag) (u : Batch C A) :
    prepare D (i.val+1) t s (readSlot C i (D i) f u) =
      readSlot C i (D i) f (prepare D i.val t s u) := by
  rw [prepare,await_comm D hs,await_comm D ht]
  rfl

theorem prepare_at_t (D : Fin n → Geometry k) (ht : t ≠ s) (u : Batch C A) :
    prepare D (t.val+1) t s (readSlot C t (D t) (true,.inl 0) u) =
      prepare D t.val t s u := by
  rw [prepare,await_comm D ht.symm]
  simp [prepare,awaitSlot]

theorem prepare_at_s (D : Fin n → Geometry k) (ht : t ≠ s) (u : Batch C A) :
    prepare D (s.val+1) t s (readSlot C s (D s) (true,.inl 1) u) =
      prepare D s.val t s u := by
  have he : (s.val+1 ≤ t.val) ↔ s.val ≤ t.val := by omega
  simp [prepare,awaitSlot,he]

theorem Vacant.await {u : Batch C A} (hu : Vacant i u) (hs : s ≠ i)
    (D : Fin n → Geometry k) (m : ℕ) (d : Bit) :
    Vacant i (awaitSlot D m s d u) := by
  unfold awaitSlot
  split
  · exact hu.readSlot hs.symm _ _
  · exact hu

theorem Vacant.prepare {u : Batch C A} (hu : Vacant i u) (ht : t ≠ i) (hs : s ≠ i)
    (D : Fin n → Geometry k) (m : ℕ) :
    Vacant i (Moderate.prepare D m t s u) :=
  (hu.await hs D m 1).await ht D m 0

theorem prepare_memory [Fintype A] (D : Fin n → Geometry k) (m : ℕ)
    (t s i : Fin n) (N : CMatrix A) (u : Batch C A) :
    stageX i ((1 : CMatrix (Fin k)) ⊗ₖ N) (prepare D m t s u) =
      prepare D m t s (stageX i ((1 : CMatrix (Fin k)) ⊗ₖ N) u) := by
  have he (j : Fin n) (d : Bit) (v : Batch C A) :
      stageX i ((1 : CMatrix (Fin k)) ⊗ₖ N) (awaitSlot D m j d v) =
        awaitSlot D m j d (stageX i ((1 : CMatrix (Fin k)) ⊗ₖ N) v) := by
    by_cases hj : m ≤ j.val
    · rw [awaitSlot,ite_eq_left hj,awaitSlot,ite_eq_left hj]
      funext ⟨x,a,z⟩
      change entry (stageX _ _ _) x a z = entry (readSlot _ _ _ _ _) x a z
      simp only [memory_entry,readSlot_entry,map_sum,map_smul]
    · simp [awaitSlot,hj]
  rw [prepare,he,he]
  rfl


end QuantumSwitch.Accuracy.Optimal.Moderate
