import Accuracy.Optimal.Moderate.Pending

/-!
# Support of an already released first coordinate

Subsequent private processing touches neither that coordinate nor its
recorded test outcome. Enlarging the supporting subspace preserves it.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
   {P Q : CMatrix (Fin k)} {u : Batch C A}

def insideX (i : Fin n) (P : CMatrix (Fin k)) (u : Batch C A) : Batch C A :=
  stageX i (P ⊗ₖ (1 : CMatrix A)) u

abbrev Holds (i : Fin n) (P : CMatrix (Fin k)) (u : Batch C A) : Prop :=
  insideX i P u = u

theorem insideX_entry (i : Fin n) (P : CMatrix (Fin k)) (u : Batch C A)
    (x : Pairs n k) (a : A) :
    entry (insideX i P u) x a =
      ∑ j, P (x i).1 j • entry u (update x i (j,(x i).2)) a := by
  rw [insideX,stageX_entry,Fintype.sum_prod_type]
  simp [Matrix.one_apply,mul_ite,ite_smul]

theorem insideX_comp (i : Fin n) (P Q : CMatrix (Fin k)) (u : Batch C A) :
    insideX i P (insideX i Q u) = insideX i (P*Q) u := by
  rw [insideX,insideX,stageX_comp,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rfl

theorem insideX_comm (hs : i ≠ s) (P : CMatrix (Fin k))
    (N : Matrix (Fin k × B) (Fin k × A) ℂ) (u : Batch C A) :
    insideX i P (stageX s N u) = stageX s N (insideX i P u) := by
  funext ⟨x,b,z⟩
  change entry (insideX _ _ _) x b z = entry (stageX _ _ _) x b z
  simp only [insideX_entry,stageX_entry,update_of_ne hs,update_of_ne hs.symm,
    update_comm hs,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem Holds.enlarge (h : Holds i P u) (he : Q * P = P) : Holds i Q u := by
  unfold Holds at *
  calc
    _ = insideX i Q (insideX i P u) := by rw [h]
    _ = u := by rw [insideX_comp,he,h]

theorem Holds.retired (h : Holds i (1-P) u) (he : Q * P = Q) : Holds i (1-Q) u :=
  h.enlarge (by rw [sub_mul,Matrix.one_mul,mul_sub,Matrix.mul_one,he,sub_self,sub_zero])

theorem Holds.next (h : Holds i P u) (hs : i ≠ s)
    (N : Matrix (Fin k × B) (Fin k × A) ℂ) : Holds i P (stageX s N u) := by
  rw [Holds,insideX_comm hs,h]

theorem Holds.read [NeZero k] (h : Holds i P u) (hs : i ≠ s)
    (D : Geometry k) (f : Flag) : Holds i P (readSlot C s D f u) := by
  unfold Holds insideX at *
  rw [← read_stage_comm hs.symm,h]

theorem Holds.local [Fintype G] {M : Matrix (Fin k × A) (Fin k × G) ℂ}
    (h : (P ⊗ₖ (1 : CMatrix A)) * M = M) (u : Batch C G) :
    Holds i P (stageX i M u) := by
  rw [Holds,insideX,stageX_comp,h]

theorem insideX_wire (i : Fin n) (P : CMatrix (Fin k)) (u : Batch C A) :
    wire C A (insideX i P u) = (site (stored i)).act P (wire C A u) := by
  rw [insideX,wire_stage]
  funext ⟨x,a,h,b,c,d,z⟩
  simp only [wireStage,localOp,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,
    zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Block.act_apply,site]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : setPair i x (j,(atPair x i).2) = update x (stored i) j := by
    have hx : update x (stored i) j (half i) = (atPair x i).2 := by
      simp [atPair,half,stored]
    rw [setPair,← hx,update_eq_self]
  rw [he]
  rfl

theorem Holds.site (h : Holds i P u) :
    (Moderate.site (stored i)).act P (wire C A u) = wire C A u := by
  rw [← insideX_wire,h]


end QuantumSwitch.Accuracy.Optimal.Moderate
