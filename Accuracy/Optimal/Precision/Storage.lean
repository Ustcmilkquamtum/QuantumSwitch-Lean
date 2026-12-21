import Accuracy.Optimal.Precision.Experiment

/-!
# The same purified recording for every logical probe
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 750000

variable {q : ℕ}

namespace Recording

variable {E Z : Type} [Fintype E] [Fintype Z] [DecidableEq E] [DecidableEq Z]
  (R : Recording k K q) (d : R.live 0)

abbrev Closed (E Z : Type) := Tape k q × R.End × E × Z
abbrev Open (k K q : ℕ) (E Z : Type) := ((Fin (2*q) → Env k K) × E) × Z

def storage (E Z : Type) [Fintype E] [Fintype Z] [DecidableEq E] [DecidableEq Z] :
    Matrix (R.Closed E Z) (Open k K q E Z) ℂ :=
  Iso.perm (R.write d ⊗ₖ (1 : CMatrix (E × Z)))
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _)

theorem storage_iso : (R.storage d E Z)ᴴ * R.storage d E Z = 1 :=
  Iso.perm_iso (Iso.right _ (R.write_iso d)) _ _

theorem store_eq (v : Open k K q E Z → ℂ) :
    R.store d v = R.storage d E Z *ᵥ v := by
  funext p
  rcases p with ⟨r,l,e,z⟩
  simp [storage,store,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Iso.perm,
    Matrix.one_apply,ite_mul,mul_ite,ite_and,Finset.sum_ite_irrel]

omit [DecidableEq E] [DecidableEq Z] in
theorem store_pair (u v : Open k K q E Z → ℂ) :
    overlap (R.store d u) (R.store d v) = overlap u v := by
  classical
  rw [store_eq,store_eq,adjoint_pair,Matrix.mulVec_mulVec,R.storage_iso,Matrix.one_mulVec]

omit [DecidableEq E] [DecidableEq Z] in
theorem store_weight (v : Open k K q E Z → ℂ) :
    weight (R.store d v) = weight v := by
  classical
  rw [store_eq,iso_weight (R.storage_iso d)]

omit [Fintype E] [Fintype Z] [DecidableEq E] [DecidableEq Z] in
theorem store_sub (u v : Open k K q E Z → ℂ) :
    R.store d (u-v) = R.store d u - R.store d v := by
  funext p
  simp [store,mul_sub,Finset.sum_sub_distrib]

end Recording

end QuantumSwitch.Accuracy.Optimal.Precision
