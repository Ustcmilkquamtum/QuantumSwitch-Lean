import Accuracy.Optimal.Precision.Archive

/-!
# Acting on a tape and on an endpoint

The ordinary circuit environment and the private memory stay in order.
Keeping the unit on both spectator systems explicit makes this an
identity for arbitrary input vectors, including derivative vectors.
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
open Moments

variable {q : ℕ}

namespace Recording
variable (P : Recording k K q) (d : P.live 0) (E : Register)

abbrev Output := Tape k q × P.End × E × Pair k

def pin (W : CMatrix (Tape k q)) (D : CMatrix (Pair k)) : CMatrix (P.Output E) :=
  W ⊗ₖ ((1 : CMatrix P.End) ⊗ₖ ((1 : CMatrix E) ⊗ₖ D))

def rawPin (W : CMatrix (Fin (2*q) → Env k K)) (D : CMatrix (Pair k)) :
    CMatrix (Open k K q E (Pair k)) :=
  Iso.perm (W ⊗ₖ ((1 : CMatrix E) ⊗ₖ D))
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

theorem pin_back (W : CMatrix (Tape k q)) (D : CMatrix (Pair k)) :
    Iso.back (P.storage d E (Pair k)) (P.pin E W D) = rawPin E (P.witness d W) D := by
  have hh : P.pin E W D = Iso.perm
      ((W ⊗ₖ (1 : CMatrix P.End)) ⊗ₖ ((1 : CMatrix E) ⊗ₖ D))
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    ext x y
    simp [pin,Iso.perm,mul_assoc]
  rw [storage,hh,Iso.back_perm,Iso.back_kronecker]
  have he : Iso.back (1 : CMatrix (E × Pair k)) ((1 : CMatrix E) ⊗ₖ D) =
      ((1 : CMatrix E) ⊗ₖ D) := by simp [Iso.back]
  rw [he]
  rfl

end Recording

namespace Pin

variable (C : Circuit k K (2*q)) (u v : Vector C) (p r : Pair k)

def read : CMatrix (Fin (2*q) → Env k K) →ₗ[ℂ] ℂ where
  toFun W := ∑ d, overlap (component C u d p) (W *ᵥ component C v d r)
  map_add' W B := by simp [Matrix.add_mulVec,overlap_add_right,Finset.sum_add_distrib]
  map_smul' a W := by simp [Matrix.smul_mulVec,overlap_smul_right,Finset.mul_sum]

theorem raw_apply (W : CMatrix (Fin (2*q) → Env k K)) (h : Fin (2*q) → Env k K)
    (d : C.env) (j : Pair k) :
    (Recording.rawPin C.env W (unit p r) *ᵥ v) ((h,d),j) =
      if p = j then (W *ᵥ component C v d r) h else 0 := by
  by_cases hj : p = j <;>
    simp [Recording.rawPin,Iso.perm,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      Matrix.one_apply,unit,Matrix.single_apply,hj,ite_mul,mul_ite,
      component]

theorem raw_read (W : CMatrix (Fin (2*q) → Env k K)) :
    overlap u (Recording.rawPin C.env W (unit p r) *ᵥ v) = read C u v p r W := by
  rw [overlap,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [raw_apply,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  rfl

theorem store (P : Recording k K q) (d : P.live 0) (W : CMatrix (Tape k q)) :
    overlap (P.store d u) (P.pin C.env W (unit p r) *ᵥ P.store d v) =
      read C u v p r (P.witness d W) := by
  rw [Recording.store_eq,Recording.store_eq,Matrix.mulVec_mulVec]
  rw [← Matrix.conjTranspose_conjTranspose (P.storage d C.env (Pair k)),
    ← adjoint_pair,Matrix.mulVec_mulVec,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc]
  change overlap u (Iso.back (P.storage d C.env (Pair k)) (P.pin C.env W (unit p r)) *ᵥ v) = _
  rw [Recording.pin_back,raw_read]

end Pin

end QuantumSwitch.Accuracy.Optimal.Precision
