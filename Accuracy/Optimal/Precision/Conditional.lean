import Accuracy.Optimal.Precision.PlanCancel

/-!
# Controlled A-tape matrices and retention of their history labels
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Shared Transcript

variable {q : ℕ}

namespace PhysicalPlan

variable {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
    (L : PhysicalPlan C P d)

def leftOrder : Private C P ≃ Tape k q × (Tape k q × C.env) × L.tapes.End where
  toFun v := let w := L.unroll v.2; (v.1,(w.1,w.2.1),w.2.2)
  invFun u := (u.1,L.unroll.symm (u.2.1.1,u.2.1.2,u.2.2))
  left_inv _ := by simp
  right_inv _ := by simp

def conditioned (U : L.tapes.End → CMatrix (Tape k q)) : CMatrix (Private C P) :=
  Iso.perm (control (Tape k q × C.env) U) L.leftOrder L.leftOrder

theorem conditioned_mul (U V : L.tapes.End → CMatrix (Tape k q)) :
    L.conditioned U * L.conditioned V = L.conditioned (fun i => U i * V i) := by
  rw [conditioned,conditioned,Iso.perm_mul,control_mul]
  rfl

theorem conditioned_star (U : L.tapes.End → CMatrix (Tape k q)) :
    (L.conditioned U)ᴴ = L.conditioned (fun i => (U i)ᴴ) := by
  change Iso.perm ((control (Tape k q × C.env) U)ᴴ) L.leftOrder L.leftOrder = _
  rw [control_star]
  rfl

theorem conditioned_id :
    L.conditioned (fun _ => 1) = 1 := by
  rw [conditioned,control_id]
  ext x y
  simp [Iso.perm,Matrix.one_apply]

theorem conditioned_entry (U : L.tapes.End → CMatrix (Tape k q)) (v u : Private C P) :
    L.conditioned U v u =
      if v.2 = u.2 then U (L.unroll v.2).2.2 v.1 u.1 else 0 := by
  have he : (L.leftOrder v).2 = (L.leftOrder u).2 ↔ v.2 = u.2 := by
    constructor
    · intro hp
      exact L.unroll.injective (congrArg
        (fun w : (Tape k q × C.env) × L.tapes.End => (w.1.1,w.1.2,w.2)) hp)
    · intro hp
      exact congrArg (fun w => (((L.unroll w).1,(L.unroll w).2.1),(L.unroll w).2.2)) hp
  simp only [conditioned,Iso.perm,Matrix.of_apply,control_entry,he]
  rfl

theorem conditioned_const (U : CMatrix (Tape k q)) :
    L.conditioned (fun _ => U) = leftTape C P U := by
  ext x y
  simp [conditioned_entry,leftTape,Matrix.one_apply,mul_ite]

theorem conditioned_proj {U : L.tapes.End → CMatrix (Tape k q)}
    (h : ∀ i, IsStarProjection (U i)) : IsStarProjection (L.conditioned U) := by
  refine ⟨?_,?_⟩
  · change L.conditioned U * L.conditioned U = L.conditioned U
    rw [conditioned_mul]
    exact congrArg L.conditioned (funext fun i => (h i).isIdempotentElem.eq)
  · change (L.conditioned U)ᴴ = L.conditioned U
    rw [conditioned_star]
    exact congrArg L.conditioned (funext fun i => (h i).isSelfAdjoint)

theorem conditioned_shown (U : L.tapes.End → CMatrix (Tape k q)) (Z : CMatrix (Fin k)) :
    attach C P (L.conditioned U) Z =
      L.showControl (fun m => U m ⊗ₖ ((1 : CMatrix (Tape k q)) ⊗ₖ Z)) := by
  ext v u
  obtain ⟨⟨⟨x,y,r⟩,⟨e,o⟩,m⟩,rfl⟩ := L.terminal.symm.surjective v
  obtain ⟨⟨⟨z,w,t⟩,⟨f,p⟩,n⟩,rfl⟩ := L.terminal.symm.surjective u
  simp only [attach,showControl,Iso.perm,Matrix.of_apply,Equiv.apply_symm_apply,
    control_entry,Matrix.kroneckerMap_apply,conditioned_entry]
  simp [terminal,unroll,Matrix.one_apply,ite_and,mul_ite,ite_mul]
  split_ifs <;> simp_all

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
