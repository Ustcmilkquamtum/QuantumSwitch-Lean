import Accuracy.Lower.Encoded.Program.Bell

/-!
# Separating the input and output words of a Choi program
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace Ports

open QuantumSwitch.Young QuantumSwitch.Young.Bell
variable {T : Type} [Fintype T] [DecidableEq T] {m : ℕ}

abbrev ListReg (T : Type) (m : ℕ) := Words m (T × T)
abbrev Tag (T : Type) (m : ℕ) := Leftovers (T × T) m

def splitReg (T : Type) (m : ℕ) : ListReg T m ≃ Words m T × Words m T where
  toFun w := (fun i => (w i).1,fun i => (w i).2)
  invFun p i := (p.1 i,p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def initial (T : Type) (m : ℕ) :
    T × ListReg T m ≃ (T × Words m T) × Words m T where
  toFun p := ((p.1,(splitReg T m p.2).1),(splitReg T m p.2).2)
  invFun p := (p.1.1,(splitReg T m).symm (p.1.2,p.2))
  left_inv _ := rfl
  right_inv _ := rfl

def finalReg (T : Type) (m : ℕ) :
    Tag T m × T ≃ Leftovers T m × Words m T where
  toFun p := (⟨p.1.1,fun j => (p.1.2 j).1⟩,
    fill T p.1.1 p.2 (fun j => (p.1.2 j).2))
  invFun p := (⟨p.1.1,fun j => (p.1.2 j,p.2 j)⟩,p.2 p.1.1)
  left_inv := by
    rintro ⟨⟨i,u⟩,x⟩
    simp only [Bell.fill_self,Prod.mk.injEq,and_true]
    apply congrArg (Sigma.mk i)
    funext j
    rw [Bell.fill_other T i _ _ j.2]
  right_inv := by
    rintro ⟨⟨i,u⟩,w⟩
    change ((⟨i,u⟩ : Leftovers T m),fill T i (w i) (restrict T i w)) = _
    rw [show fill T i (w i) (restrict T i w) = w from
      (Equiv.funSplitAt i T).symm_apply_apply w]

def projector (Q : CMatrix (Words m T)) : CMatrix (ListReg T m) :=
  (Q ⊗ₖ (1 : CMatrix (Words m T))).submatrix (splitReg T m) (splitReg T m)

omit [Fintype T] in
theorem projector_self {Q : CMatrix (Words m T)} (hQ : Qᴴ = Q) :
    (projector Q)ᴴ = projector Q := by
  simp only [projector,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,hQ]

theorem projector_square {Q : CMatrix (Words m T)} (hQ : Q * Q = Q) :
    projector Q * projector Q = projector Q := by
  simp only [projector,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,hQ,Matrix.one_mul]

omit [Fintype T] in
theorem projector_one : projector (1 : CMatrix (Words m T)) = 1 := by
  ext i j
  simp [projector,Matrix.one_apply]

omit [Fintype T] in
theorem initial_projector (Q : CMatrix (Words m T)) :
    (1 : CMatrix T) ⊗ₖ projector Q =
      (((1 : CMatrix T) ⊗ₖ Q) ⊗ₖ (1 : CMatrix (Words m T))).submatrix
        (initial T m) (initial T m) := by
  ext x y
  simp only [projector,Matrix.kroneckerMap_apply,Matrix.submatrix_apply,mul_assoc]
  rfl

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
