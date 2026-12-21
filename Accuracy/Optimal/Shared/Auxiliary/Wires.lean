import Accuracy.Optimal.Shared.Auxiliary.History
import Accuracy.Optimal.Moments.Tape

/-!
# Appending tests without touching earlier released registers

The external register, test list and helper list are kept separate. A
test moves to the front of the test list. Any other outcome returns the
unused wire to the external register.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young
namespace Retirer

abbrev Wires (T : Type) (X : Register) (m n : ℕ) := (X × Words m T) × Words n T

variable {T : Type} [Fintype T] [DecidableEq T] {m n n' : ℕ}

abbrev remains (T : Type) [Fintype T] [DecidableEq T] (X : Register) : Bool → Register
  | false => Register.of (X × T)
  | true => X

def arrange (T : Type) [Fintype T] [DecidableEq T] (X : Register) (m n : ℕ) :
    (b : Bool) → (X × Words m T) × T × Words n T ≃ Wires T (remains T X b) (m+b.toNat) n
  | false => {
      toFun p := (((p.1.1,p.2.1),p.1.2),p.2.2)
      invFun p := ((p.1.1.1,p.1.2),p.1.1.2,p.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  | true => {
      toFun p := ((p.1.1,headEquiv T m (p.2.1,p.1.2)),p.2.2)
      invFun p := ((p.1.1,((headEquiv T m).symm p.1.2).2),((headEquiv T m).symm p.1.2).1,p.2)
      left_inv _ := by simp
      right_inv _ := by simp }

def factor (X : Register) (A : CMatrix (Words m T)) (B : CMatrix (Words n T)) :
    CMatrix (Wires T X m n) := ((1 : CMatrix X) ⊗ₖ A) ⊗ₖ B

theorem arrange_factor (X : Register) (b : Bool) (A : CMatrix T) (B : CMatrix (Words n T)) :
    (factor (remains T X b) (wordPower (m+b.toNat) A) B).submatrix
      (arrange T X m n b) (arrange T X m n b) =
      ((1 : CMatrix X) ⊗ₖ wordPower m A) ⊗ₖ ((if b then A else 1) ⊗ₖ B) := by
  ext ⟨⟨x,u⟩,i,v⟩ ⟨⟨y,w⟩,j,z⟩
  cases b
  · simp [arrange,factor,Matrix.kroneckerMap_apply,Matrix.one_apply,remains]
    split_ifs <;> simp_all
  · have hh := congrArg (fun M => M (i,u) (j,w)) (head_word m A)
    simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply] at hh
    simp [arrange,factor,Matrix.kroneckerMap_apply,hh,remains]
    ring

theorem reindex_pull {A B J K : Type} [Fintype B] [Fintype K]
    (f : A ≃ J) (g : B ≃ K) (U : Matrix B A ℂ) (V : CMatrix K) :
    (U.submatrix g.symm f.symm)ᴴ * V * U.submatrix g.symm f.symm =
      (Uᴴ * V.submatrix g g * U).submatrix f.symm f.symm := by
  have he : V = (V.submatrix g g).submatrix g.symm g.symm := by ext; simp
  conv_lhs => rw [he]
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]

def wireMap (X : Register) (m : ℕ) (b : Bool)
    (U : Matrix (T × Words n' T) (T × Words n T) ℂ) :
    Matrix (Wires T (remains T X b) (m+b.toNat) n') (Wires T (Register.of (X × T)) m n) ℂ :=
  ((1 : CMatrix (X × Words m T)) ⊗ₖ U).submatrix
    (arrange T X m n' b).symm (arrange T X m n false).symm

def inserted (X : Register) (A : CMatrix (Words m T)) (B : CMatrix (T × Words n T)) :
    CMatrix (Wires T (Register.of (X × T)) m n) :=
  (((1 : CMatrix X) ⊗ₖ A) ⊗ₖ B).submatrix
    (arrange T X m n false).symm (arrange T X m n false).symm

theorem wire_pull (X : Register) (m : ℕ) (b : Bool)
    (U : Matrix (T × Words n' T) (T × Words n T) ℂ)
    (A : CMatrix T) (B : CMatrix (Words n' T)) :
    (wireMap X m b U)ᴴ * factor (remains T X b) (wordPower (m+b.toNat) A) B * wireMap X m b U =
      inserted X (wordPower m A) (Uᴴ * ((if b then A else 1) ⊗ₖ B) * U) := by
  refine (reindex_pull (arrange T X m n false) (arrange T X m n' b)
    ((1 : CMatrix (X × Words m T)) ⊗ₖ U) (factor (remains T X b) (wordPower (m+b.toNat) A) B)).trans ?_
  rw [arrange_factor,conjTranspose_kronecker,conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

end Retirer

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
