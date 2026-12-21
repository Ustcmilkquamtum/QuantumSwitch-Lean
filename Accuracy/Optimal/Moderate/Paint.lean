import Accuracy.Optimal.Moderate.MaskPorts

/-! # Applying one fixed filter to the passing tests of a prefix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}


variable {I : Finset (Fin n)}

def paint (I : Finset (Fin n)) (P : CMatrix (Fin k)) (u : Batch C A) : Batch C A :=
  (wire C A).symm ((ports (entire n)).act (masked I P) (wire C A u))

theorem paint_empty (P : CMatrix (Fin k)) (u : Batch C A) : paint ∅ P u = u := by
  have he : masked (∅ : Finset (Fin n)) P = 1 := by
    simp [masked,Words.tensor_one]
  rw [paint,he,Block.act_one,LinearEquiv.symm_apply_apply]

theorem paint_wire (I : Finset (Fin n)) (P : CMatrix (Fin k)) (u : Batch C A) :
    wire C A (paint I P u) = (ports (xs I)).act (wordPower I.card P) (wire C A u) := by
  rw [paint,LinearEquiv.apply_symm_apply,mask_ports]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem paint_insert (hi : i ∉ I) (P : CMatrix (Fin k)) (u : Batch C A) :
    paint (insert i I) P u = insideX i P (paint I P u) := by
  apply (wire C A).injective
  rw [insideX_wire,paint,paint,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
     masked_insert _ hi,Block.act_mul,mask_site]

theorem paint_comm (hs : s ∉ I) (P : CMatrix (Fin k))
    (M : Matrix (Fin k × B) (Fin k × A) ℂ) (u : Batch C A) :
    paint I P (stageX s M u) = stageX s M (paint I P u) := by
  induction I using Finset.induction_on with
  | empty => rw [paint_empty,paint_empty]
  | @insert i I hi ih =>
    simp only [Finset.mem_insert,not_or] at hs
    rw [paint_insert hi,paint_insert hi,ih hs.2,insideX_comm (Ne.symm hs.1)]

theorem paint_memory (I : Finset (Fin n)) (s : Fin n) (P : CMatrix (Fin k))
    (M : CMatrix A) (u : Batch C A) :
    paint I P (stageX s ((1 : CMatrix (Fin k)) ⊗ₖ M) u) =
      stageX s ((1 : CMatrix (Fin k)) ⊗ₖ M) (paint I P u) := by
  induction I using Finset.induction_on with
  | empty => rw [paint_empty,paint_empty]
  | @insert i I hi ih =>
    rw [paint_insert hi,paint_insert hi,ih]
    by_cases e : i = s
    · subst i
      rw [insideX,insideX,stageX_comp,stageX_comp,← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one,Matrix.one_mul]
    · rw [insideX_comm e]

variable [NeZero k]

theorem paint_read (hs : s ∉ I) (P : CMatrix (Fin k))
    (D : Geometry k) (f : Flag) (u : Batch C A) :
    paint I P (readSlot C s D f u) = readSlot C s D f (paint I P u) := by
  induction I using Finset.induction_on with
  | empty => rw [paint_empty,paint_empty]
  | @insert i I hi ih =>
    simp only [Finset.mem_insert,not_or] at hs
    rw [paint_insert hi,paint_insert hi,ih hs.2,insideX,insideX,read_stage_comm hs.1]

theorem Vacant.paint {u : Batch C A} (hu : Vacant s u) (hs : s ∉ I) (P : CMatrix (Fin k)) :
    Vacant s (Moderate.paint I P u) := by
  induction I using Finset.induction_on with
  | empty => rwa [paint_empty]
  | @insert i I hi ih =>
    simp only [Finset.mem_insert,not_or] at hs
    rw [paint_insert hi]
    exact (ih hs.2).stageX hs.1 _

end QuantumSwitch.Accuracy.Optimal.Moderate
