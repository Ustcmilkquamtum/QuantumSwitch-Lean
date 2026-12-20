import Accuracy.Lower.Frame.Bundle
import Accuracy.Lower.Frame.ReplaceMap

/-!
# A map on a single private record

It acts trivially on the spectator. It therefore commutes with a
general marked operation at any other query. At its own query it
changes the output Kraus coordinates.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function
open scoped Kronecker

variable {T X Y : Register} {n : ℕ} {E R S : Type} [Fintype E] [Fintype R] [Fintype S]
  [DecidableEq R] [DecidableEq S] {C : Comb T X Y n} {b : Base T E n}
  {s t : Fin n} {u v : Space C E R → ℂ} {F : E → CMatrix T}

def recordOp (C : Comb T X Y n) (R : Type) [Fintype R] [DecidableEq R]
    (s : Fin n) (M : CMatrix E) := touch C s ((1 : CMatrix R) ⊗ₖ M)

theorem recordOp_apply (s : Fin n) (M : CMatrix E) (v : Space C E R → ℂ)
    (a : R) (h : Fin n → E) (y : C.env × Y) :
    recordOp C R s M v (a,h,y) = ∑ e, M (h s) e * v (a,update h s e,y) := by
  simp [recordOp, touch_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

theorem recordOp_adjoint (s : Fin n) (M : CMatrix E) (u v : Space C E R → ℂ) :
    overlap u (recordOp C R s M v) = overlap (recordOp C R s Mᴴ u) v := by
  rw [recordOp, touch_adjoint, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rfl

theorem recordOp_bound {a : ℝ} {M : CMatrix E} (h : Bound a M) (s : Fin n)
    (v : Space C E R → ℂ) : weight (recordOp C R s M v) ≤ a * weight v :=
  touch_bound h.tensor_left s v

theorem recordOp_touch (hst : s ≠ t) (M : CMatrix E) (N : Matrix (S × E) (R × E) ℂ)
    (v : Space C E R → ℂ) :
    recordOp C S s M (touch C t N v) = touch C t N (recordOp C R s M v) := by
  funext ⟨a,h,y⟩
  simp only [recordOp_apply, touch_apply, update_of_ne hst, update_of_ne (Ne.symm hst),
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro e _
  rw [Function.update_comm hst, mul_left_comm]

theorem recordOp_atom (s : Fin n) (M : CMatrix E) (A : Family T E n) (r : R) (x : X) :
    recordOp C R s M (atom C A r x) = atom C (update A s (changeRecord M (A s))) r x := by
  funext ⟨a,h,y⟩
  by_cases hr : r = a <;> simp [recordOp_apply, atom, hr, lines_change, Matrix.sum_apply]

theorem recordOp_replace [Nonempty E] (hv : v ∈ sector C R (b.before s.val))
    (M : CMatrix E) (F : E → CMatrix T) :
    recordOp C R s M (replaceMap C R b s F v) =
      replaceMap C R b s (changeRecord M F) v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨A,hA,r,x,rfl⟩ := hv
    rw [replaceMap_atom hA, replaceMap_atom hA, recordOp_atom, update_self, update_idem]
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add, map_add, map_add, hi, hj]
  | smul _ _ _ hi => rw [map_smul, map_smul, map_smul, hi]

theorem recordOp_before (ht : s < t) (M : CMatrix E) (hv : v ∈ sector C R (b.before t.val)) :
    recordOp C R s M v ∈ sector C R (b.before t.val) := Base.touch_before ht _ hv

variable {k : ℕ}

theorem opening_unit (G : Geometry k) (c d : Bit) (mask : Finset (Pair k))
    (s : Fin n) (v : Space C (Private k) R → ℂ) (l p : Pair k) :
    expose C (Private k) R p (touch C s (G.opening c d mask (withUnit R l)) v) =
      if p ∈ mask then recordOp C R s (G.signal c d p (unitEntry l)) v else 0 := by
  funext ⟨a,h,y⟩
  change touch C s _ v ((p,a),h,y) = _
  rw [touch_corners]
  by_cases hp : p ∈ mask
  · rw [ite_eq_left hp, recordOp_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp [Geometry.opening_corner, hp, withUnit_corner]
    · intro r _ hr
      simp [Geometry.opening_corner, hp, withUnit_corner, Ne.symm hr]
  · simp [Geometry.opening_corner, hp]

end QuantumSwitch.Accuracy.Lower.Frame
