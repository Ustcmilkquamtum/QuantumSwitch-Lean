import Accuracy.Lower.Past.Slice

/-!
# A centered operator has zero expectation on a flat diagonal kernel
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

theorem matrix_sum {H U : Type} [Fintype H] [Fintype U] (Q : CMatrix H)
    (A : H → U → ℂ) :
    (∑ t, overlap (fun x => A x t) (Q *ᵥ fun x => A x t)) =
      ∑ x, ∑ y, Q x y * overlap (A x) (A y) := by
  simp only [overlap,Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

variable {k n : ℕ} [NeZero k] {s : Fin n}

abbrev Remainder (k : ℕ) [NeZero k] (s : Fin n) := {x : Head k s // Y x = 0}

def restore (k : ℕ) [NeZero k] (s : Fin n) : Remainder k s × Fin k ≃ Head k s where
  toFun p := setY p.1.val p.2
  invFun x := (⟨setY x 0,by simp⟩,Y x)
  left_inv p := by
    apply Prod.ext
    · exact Subtype.ext (by simp [← p.1.property])
    · simp
  right_inv x := by simp

theorem trace_zero {U : Type} [Fintype U] (A : Head k s → U → ℂ)
    (ha : ∀ x y i j, overlap (A (setY x i)) (A (setY y j)) =
      if i = j then overlap (A (setY x 0)) (A (setY y 0)) else 0)
    (Q : CMatrix (Head k s)) (hQ : ∀ x y, ∑ i, Q (setY x i) (setY y i) = 0) :
    (∑ t, overlap (fun x => A x t) (Q *ᵥ fun x => A x t)) = 0 := by
  rw [matrix_sum,← (restore k s).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  have he (i : Fin k) : (∑ y, Q (setY x.val i) y * overlap (A (setY x.val i)) (A y)) =
      ∑ y : Remainder k s, Q (setY x.val i) (setY y.val i) *
        overlap (A (setY x.val 0)) (A (setY y.val 0)) := by
    rw [← (restore k s).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [restore,Equiv.coe_fn_mk]
    rw [Finset.sum_eq_single i]
    · rw [ha,ite_eq_left rfl]
    · intro j _ hj
      rw [ha,ite_eq_right hj.symm,mul_zero]
    · simp
  simp only [restore,Equiv.coe_fn_mk,he]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun y _ => by rw [← Finset.sum_mul,hQ,zero_mul]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
