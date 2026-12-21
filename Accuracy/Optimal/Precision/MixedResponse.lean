import Accuracy.Optimal.Precision.PlanPull
import Accuracy.Optimal.Precision.WeightedZero

/-!
# Pulling a private test through unequal oracle calls

The same formula covers a marked regular call, a marked derivative and
the quadratic form of two marked derivatives.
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

namespace Live

variable {M N X Y : Register} {E : Type} [Fintype E]
    (D D' : E → Matrix Y X ℂ)

def cross (C : CMatrix (E × M)) : CMatrix (X × M) :=
  (before D M)ᴴ * ((1 : CMatrix Y) ⊗ₖ C) * before D' M

theorem cross_self (C : CMatrix (E × M)) :
    cross D D C = response D C := rfl

theorem process_cross (I : Matrix N (E × M) ℂ) (B : CMatrix N) :
    (process D I)ᴴ * ((1 : CMatrix Y) ⊗ₖ B) * process D' I =
      cross D D' (Iso.back I B) := by
  rw [process_before,process_before,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.mul_assoc ((1 : CMatrix Y) ⊗ₖ B),
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_assoc
      ((1 : CMatrix Y) ⊗ₖ Iᴴ),← Matrix.mul_kronecker_mul,Matrix.one_mul,
    cross,Iso.back,Matrix.mul_assoc Iᴴ,Matrix.mul_assoc]

theorem cross_entry (C : CMatrix (E × M)) (x z : X) (m n : M) :
    cross D D' C (x,m) (z,n) =
      ∑ e, ∑ f, C (e,m) (f,n) * ((D e)ᴴ * D' f) x z := by
  simp only [cross,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,before,Iso.perm,exchange,Equiv.coe_fn_symm_mk,
    Equiv.refl_apply,Matrix.of_apply,Matrix.kroneckerMap_apply,Iso.expose]
  simp only [Matrix.one_apply,apply_ite star,ite_mul,mul_ite,star_zero,zero_mul,
    mul_zero,one_mul,mul_one,Finset.sum_ite_irrel]
  simp
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Live

namespace Round

variable {X Y M : Register} (P : Round (Device k K) X Y)

theorem prod_second (A D : Box k K) (C : CMatrix (Env k K)) :
    (∑ e, ∑ f, C e f • ((P.secondCall A e)ᴴ * P.secondCall D f)) =
      P.Vᴴ * (mixed A (changeRecord (T := Device k K) C D) ⊗ₖ (1 : CMatrix P.S)) * P.V := by
  have he (e f : Env k K) :
      (P.secondCall A e)ᴴ * P.secondCall D f =
        P.Vᴴ * (((A e)ᴴ * D f) ⊗ₖ (1 : CMatrix P.S)) * P.V := by
    rw [secondCall,secondCall,Iso.pull_chain P.isoD,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.mul_assoc,
      ← Matrix.mul_assoc ((A e)ᴴ ⊗ₖ (1 : CMatrix P.S)),← Matrix.mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_assoc]
  have hs (e f : Env k K) :
      C e f • ((P.secondCall A e)ᴴ * P.secondCall D f) =
        P.Vᴴ * (C e f • (((A e)ᴴ * D f) ⊗ₖ (1 : CMatrix P.S))) * P.V := by
    rw [he,Matrix.mul_smul,Matrix.smul_mul]
  simp only [hs,← Matrix.sum_mul,← Matrix.mul_sum]
  congr 2
  change _ = (innerStep (T := Device k K) A (changeRecord (T := Device k K) C D)) ⊗ₖ (1 : CMatrix P.S)
  ext x y
  simp [innerStep,changeRecord,Matrix.sum_apply,Matrix.mul_sum,Finset.sum_mul,mul_assoc]

theorem second_cross (A D : Box k K) (C : CMatrix (Env k K × M))
    (x z : P.firstWire) (m n : M) :
    Live.cross (X := P.firstWire) (P.secondCall A) (P.secondCall D) C (x,m) (z,n) =
      (P.Vᴴ * (mixed A (changeRecord (T := Device k K) (part C m n) D) ⊗ₖ (1 : CMatrix P.S)) * P.V) x z := by
  rw [Live.cross_entry,← prod_second]
  simp only [part,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

end Round

end QuantumSwitch.Accuracy.Optimal.Precision
