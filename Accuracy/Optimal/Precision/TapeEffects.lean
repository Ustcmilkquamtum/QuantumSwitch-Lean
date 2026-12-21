import Accuracy.Optimal.Precision.BankHistory

/-!
# Private operators on the identified double tape

The A coordinate is the publicly selected tape of the recorded
protocol. The B coordinate is recovered by undoing the final display.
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

abbrev Private (C : Circuit k K (2*q)) (P : Recording k K q) :=
  P.HistorySpace C.env

def unroll : P.End × C.env ≃ Tape k q × C.env × L.tapes.End where
  toFun p := let x := (L.display.live (Fin.last q)).symm p.1; (x.1,p.2,x.2)
  invFun u := (L.display.live (Fin.last q) (u.1,u.2.2),u.2.1)
  left_inv u := by simp
  right_inv u := by simp

def leftTape (C : Circuit k K (2*q)) (P : Recording k K q)
    (U : CMatrix (Tape k q)) : CMatrix (Private C P) :=
  U ⊗ₖ (1 : CMatrix (P.End × C.env))

def rightTape (V : L.tapes.End → CMatrix (Tape k q)) : CMatrix (Private C P) :=
  (1 : CMatrix (Tape k q)) ⊗ₖ
    Iso.perm (control C.env V) L.unroll L.unroll

theorem split_commute (U : CMatrix (Tape k q)) (V : L.tapes.End → CMatrix (Tape k q)) :
    leftTape C P U * L.rightTape V = L.rightTape V * leftTape C P U := by
  simp only [leftTape,rightTape,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem leftTape_star (U : CMatrix (Tape k q)) :
    (leftTape C P U)ᴴ = leftTape C P Uᴴ := by
  rw [leftTape,leftTape,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem rightTape_star (V : L.tapes.End → CMatrix (Tape k q)) :
    (L.rightTape V)ᴴ = L.rightTape (fun m => (V m)ᴴ) := by
  rw [rightTape,rightTape,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← control_star]
  rfl

def attach (C : Circuit k K (2*q)) (P : Recording k K q)
    (A : CMatrix (Private C P)) (Z : CMatrix (Fin k)) : CMatrix (Final C P) :=
  (1 : CMatrix (WireOut k K)) ⊗ₖ (A ⊗ₖ Z)

theorem left_shown (U : CMatrix (Tape k q)) (Z : CMatrix (Fin k)) :
    attach C P (leftTape C P U) Z =
      L.showControl (fun _ => U ⊗ₖ ((1 : CMatrix (Tape k q)) ⊗ₖ Z)) := by
  ext v u
  obtain ⟨⟨⟨x,y,r⟩,⟨e,o⟩,m⟩,rfl⟩ := L.terminal.symm.surjective v
  obtain ⟨⟨⟨z,w,t⟩,⟨f,p⟩,n⟩,rfl⟩ := L.terminal.symm.surjective u
  simp only [attach,leftTape,showControl,Iso.perm,Matrix.of_apply,
    Equiv.apply_symm_apply,control_entry,Matrix.kroneckerMap_apply]
  simp [terminal,Matrix.one_apply,ite_and,mul_ite,ite_mul]
  split_ifs <;> simp_all

theorem right_shown (V : L.tapes.End → CMatrix (Tape k q)) (Z : CMatrix (Fin k)) :
    attach C P (L.rightTape V) Z =
      L.showControl (fun m => (1 : CMatrix (Tape k q)) ⊗ₖ (V m ⊗ₖ Z)) := by
  ext v u
  obtain ⟨⟨⟨x,y,r⟩,⟨e,o⟩,m⟩,rfl⟩ := L.terminal.symm.surjective v
  obtain ⟨⟨⟨z,w,t⟩,⟨f,p⟩,n⟩,rfl⟩ := L.terminal.symm.surjective u
  simp only [attach,rightTape,showControl,Iso.perm,Matrix.of_apply,
    Equiv.apply_symm_apply,control_entry,Matrix.kroneckerMap_apply]
  simp [terminal,unroll,Matrix.one_apply,ite_and,mul_ite,ite_mul]
  split_ifs <;> simp_all
  by_cases h : x = z
  · subst z; simp
  · simp [h]

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
