import Accuracy.Optimal.Precision.Pull

/-!
# Weighted pullback for live memory and private outcomes
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open scoped MatrixOrder ComplexOrder Kronecker

namespace Live

variable {M N X Y : Register} {E : Type} [Fintype E]

def before (D : E → Matrix Y X ℂ) (M : Register) :
    Matrix (Y × E × M) (X × M) ℂ :=
  Iso.perm (Iso.expose D ⊗ₖ (1 : CMatrix M)) (exchange Y E M).symm (Equiv.refl _)

def response (D : E → Matrix Y X ℂ) (C : CMatrix (E × M)) : CMatrix (X × M) :=
  Iso.back (before D M) ((1 : CMatrix Y) ⊗ₖ C)

theorem response_mono (D : E → Matrix Y X ℂ) {C F : CMatrix (E × M)} (h : C ≤ F) :
    response D C ≤ response D F :=
  Iso.back_mono _ (Iso.left_mono zero_le_one h)

theorem process_before (D : E → Matrix Y X ℂ) (I : Matrix N (E × M) ℂ) :
    process D I = ((1 : CMatrix Y) ⊗ₖ I) * before D M := by
  ext ⟨y,n⟩ ⟨x,m⟩
  simp [process,Matrix.mul_apply,Fintype.sum_prod_type,before,Iso.perm,Iso.expose,
    exchange,Matrix.one_apply,mul_ite,mul_comm]

theorem process_back (D : E → Matrix Y X ℂ) (I : Matrix N (E × M) ℂ)
    (B : CMatrix N) :
    Iso.back (process D I) ((1 : CMatrix Y) ⊗ₖ B) = response D (Iso.back I B) := by
  rw [process_before,Iso.back_comp,Iso.back_kronecker,Iso.back_one (by simp)]
  rfl

theorem response_id [DecidableEq E] {D : E → Matrix Y X ℂ} (hd : ∑ e, (D e)ᴴ * D e = 1)
    (B : CMatrix M) :
    response D ((1 : CMatrix E) ⊗ₖ B) = (1 : CMatrix X) ⊗ₖ B := by
  have he : (1 : CMatrix Y) ⊗ₖ ((1 : CMatrix E) ⊗ₖ B) =
      Iso.perm ((1 : CMatrix (E × Y)) ⊗ₖ B)
        (exchange Y E M).symm (exchange Y E M).symm := by
    ext ⟨y,e,m⟩ ⟨z,f,n⟩
    simp [Iso.perm,exchange, Matrix.one_apply, ite_and, ite_mul, mul_ite]
  rw [response,he,before,Iso.back_perm,Iso.back_kronecker,
    Iso.back_one (Iso.expose_iso hd)]
  simp only [show Iso.back (1 : CMatrix M) B = B by simp [Iso.back]]
  rfl

theorem process_le [DecidableEq E] {D : E → Matrix Y X ℂ} (hd : ∑ e, (D e)ᴴ * D e = 1)
    {I : Matrix N (E × M) ℂ} {A : CMatrix M} {B : CMatrix N}
    (hi : Iso.back I B ≤ (1 : CMatrix E) ⊗ₖ A) :
    Iso.back (process D I) ((1 : CMatrix Y) ⊗ₖ B) ≤ (1 : CMatrix X) ⊗ₖ A := by
  rw [process_back, ← response_id hd A]
  exact response_mono _ hi

theorem response_entry (D : E → Matrix Y X ℂ) (C : CMatrix (E × M)) (x z : X) (m n : M) :
    response D C (x,m) (z,n) =
      ∑ e : E, ∑ f : E, C (e,m) (f,n) * ((D e)ᴴ * D f) x z := by
  simp only [response,Iso.back,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,before,Iso.perm,exchange, Equiv.coe_fn_symm_mk,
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

end QuantumSwitch.Accuracy.Optimal.Precision
