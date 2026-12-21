import Accuracy.Optimal.Precision.RouteFrame
import Accuracy.Optimal.Precision.RouteLocal

/-!
# Transport of one physical call across live memory

For a fixed environment label the accessible and private operations
act on distinct tensor factors. Summing their Kronecker products
retains all outcomes and implements the same isometry as a sequential
application with an inaccessible environment.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option synthInstance.maxSize 512

namespace Live

variable {A B X Y M N R : Register} {E : Type} [Fintype E]

def extend (R : Register) (D : E → Matrix B A ℂ)
    (P : Matrix (A × R) X ℂ) (Q : Matrix Y (B × R) ℂ)
    (e : E) : Matrix Y X ℂ := Q * ((D e ⊗ₖ (1 : CMatrix R)) * P)

theorem extend_iso (R : Register) {D : E → Matrix B A ℂ}
    {P : Matrix (A × R) X ℂ} {Q : Matrix Y (B × R) ℂ}
    (hd : ∑ e, (D e)ᴴ * D e = 1) (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1) :
    ∑ e, (extend R D P Q e)ᴴ * extend R D P Q e = 1 := by
  simp only [extend, Iso.pull_chain hq]
  simp only [Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have HE (e : E) :
      (Pᴴ * ((D e)ᴴ ⊗ₖ (1 : CMatrix R))) * ((D e ⊗ₖ (1 : CMatrix R)) * P) =
        Pᴴ * (((D e)ᴴ * D e) ⊗ₖ (1 : CMatrix R)) * P := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((D e)ᴴ ⊗ₖ (1 : CMatrix R)),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]
  simp only [HE, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hs :
      (∑ e, ((D e)ᴴ * D e) ⊗ₖ (1 : CMatrix R)) = (1 : CMatrix (A × R)) := by
    rw [← Matrix.one_kronecker_one,← hd]
    ext ⟨a,r⟩ ⟨b,s⟩
    simp [Matrix.sum_apply,Finset.sum_mul]
  rw [hs, Matrix.mul_one,hp]

def process (D : E → Matrix Y X ℂ) (C : Matrix N (E × M) ℂ) :
    Matrix (Y × N) (X × M) ℂ :=
  Matrix.of fun p q => ∑ e, D e p.1 q.1 * C p.2 (e,q.2)

def exchange (Y : Register) (E : Type) (M : Register) :
    (E × Y) × M ≃ Y × (E × M) where
  toFun p := (p.1.2,p.1.1,p.2)
  invFun p := ((p.2.1,p.1),p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem process_factor (D : E → Matrix Y X ℂ) (C : Matrix N (E × M) ℂ) :
    process D C = Iso.perm ((1 : CMatrix Y) ⊗ₖ C)
        (Equiv.refl _) (exchange Y E M) *
      (Iso.expose D ⊗ₖ (1 : CMatrix M)) := by
  ext ⟨y,n⟩ ⟨x,m⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [Iso.perm,exchange,process,Iso.expose,Matrix.one_apply,ite_mul,mul_ite,mul_comm]

theorem process_iso [DecidableEq E] {D : E → Matrix Y X ℂ} {C : Matrix N (E × M) ℂ}
    (hd : ∑ e, (D e)ᴴ * D e = 1) (hc : Cᴴ * C = 1) :
    (process D C)ᴴ * process D C = 1 := by
  rw [process_factor]
  exact Iso.chain (Iso.perm_iso (Iso.left _ hc) _ _) (Iso.right _ (Iso.expose_iso hd))

end Live

end QuantumSwitch.Accuracy.Optimal.Precision
