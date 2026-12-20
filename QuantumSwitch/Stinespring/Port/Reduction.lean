import QuantumSwitch.Stinespring.Port.Rotation
import QuantumSwitch.Stinespring.Port.Central

/-!
# Passing unitary symmetry through a partial trace

The selected input-output pair inherits the conjugate-by-standard
action. The traced-out factor is allowed to be arbitrarily large.
-/

namespace QuantumSwitch.Port

open QIT Matrix
open scoped Kronecker

noncomputable section

section Trace

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
theorem cyclic_right (D : CMatrix (X × Y)) (V : CMatrix Y) :
    partialTraceB (((1 : CMatrix X) ⊗ₖ V) * D) =
      partialTraceB (D * ((1 : CMatrix X) ⊗ₖ V)) := by
  ext x y
  simp [partialTraceB, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, mul_ite]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq X] in
theorem pull_left (D : CMatrix (X × Y)) (U : CMatrix X) :
    partialTraceB ((U ⊗ₖ (1 : CMatrix Y)) * D) = U * partialTraceB D := by
  ext x y
  simp [partialTraceB, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul, mul_ite, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq X] in
theorem pull_right (D : CMatrix (X × Y)) (U : CMatrix X) :
    partialTraceB (D * (U ⊗ₖ (1 : CMatrix Y))) = partialTraceB D * U := by
  ext x y
  simp [partialTraceB, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem partialTrace_commutes (D : CMatrix (X × Y)) (U : CMatrix X) (V : CMatrix Y)
    (hv : Vᴴ * V = 1) (h : Commute D (U ⊗ₖ V)) : Commute (partialTraceB D) U := by
  have h' : V * Vᴴ = 1 := mul_eq_one_comm.mp hv
  have he := cyclic_right (D * (U ⊗ₖ V)) Vᴴ
  conv_lhs at he => rw [h.eq, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hv, Matrix.one_mul]
  conv_rhs at he => rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, h', Matrix.mul_one]
  rw [pull_left, pull_right] at he
  exact he.symm

end Trace

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def reorder (T : Type) (r : Fin n) :
    Sender T n ≃ ((T × T) × Young.Bell.Rest T r) :=
  (Equiv.prodCongr (Equiv.refl T) (pick T r)).trans (Equiv.prodAssoc _ _ _).symm

theorem reduce_commutes (U : Rotation T) (r : Fin n) (B : CMatrix (Sender T n))
    (h : Commute B (action U n)) : Commute (reduce r B) (pairAction U) := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ (reorder T r)
  have he : f (action U n) = pairAction U ⊗ₖ onRest U r := by
    ext ⟨⟨x,a⟩,u⟩ ⟨⟨y,b⟩,v⟩
    exact action_split U r x y a b u v
  have h' : Commute (f B) (pairAction U ⊗ₖ onRest U r) := by
    rw [← he]
    exact h.map f
  exact partialTrace_commutes (f B) _ _ (rest_unitary U r) h'

theorem weighted_commutes (U : Rotation T) (r : Fin n) (c : YoungDiagram → ℝ) :
    Commute (weighted (central T n c) (effect T n r)) (action U n) := by
  have hl : Commute (lift (central T n c)) (action U n) := by
    unfold Commute SemiconjBy lift action
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      (central_tensor T n c U.val).eq]
  have hh : (lift (central T n c))ᴴ = lift (central T n c) := by
    rw [lift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, central_adjoint]
  rw [weighted, hh]
  exact (hl.mul_left (effect_action U r)).mul_left hl

theorem reduced_sum_commutes (U : Rotation T) (n : ℕ) (c : YoungDiagram → ℝ) :
    Commute (∑ r, reduce r (weighted (central T n c) (effect T n r))) (pairAction U) := by
  unfold Commute SemiconjBy
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun r _ => (reduce_commutes U r _ (weighted_commutes U r c)).eq

end

end QuantumSwitch.Port
