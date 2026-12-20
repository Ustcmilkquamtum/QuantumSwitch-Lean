import Accuracy.Allocation.Physical.Query
import Accuracy.Allocation.Overlap
import Accuracy.Allocation.Transfer

/-! # The erasure effect and the vanishing marked effect -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem swap_blocks {A B U V R : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [AddCommMonoid R] (f : A → B → U → V → R) :
    (∑ a, ∑ b, ∑ u, ∑ v, f a b u v) = ∑ u, ∑ v, ∑ a, ∑ b, f a b u v := by
  let g (x : A × B) (y : U × V) := f x.1 x.2 y.1 y.2
  simpa only [Fintype.sum_prod_type,g] using
    (Finset.sum_comm (s := (Finset.univ : Finset (A × B)))
      (t := (Finset.univ : Finset (U × V))) (f := g))

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register}
    (C : Layout I T) (p : ℝ) {Z : CMatrix (Pair I)}

omit [DecidableEq I] in
theorem weighted_effect (U G : CMatrix (Letter I)) :
    (∑ x, ∑ y, G x y • ((emit C p U x)ᴴ * emit C p U y)) =
      ∑ a, ∑ b, (Uᴴ * (G*U)) a b • ((base C p a)ᴴ * base C p b) := by
  simp only [emit,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Finset.smul_sum,smul_smul]
  rw [swap_blocks,Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.mul_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  ring

omit [DecidableEq I] in
theorem base_off (a b : Letter I) (h : a.1 ≠ b.1) :
    (base C p a)ᴴ * base C p b = 0 := by
  have hn : C.E a.1 a.2.2 ≠ C.E b.1 b.2.2 := fun e => h ((flag_inj C _ _ _ _).mp e).1
  ext i j
  simp [base,Matrix.mul_apply,Matrix.single_apply,
    ite_mul,mul_ite,ite_and,hn]

theorem marked_effect (hz : ‖Z‖ ≤ 1/2) (α β : Pair I) :
    (∑ x, ∑ y, ((L Z)⁻¹ * unit 0 1 α β * (L Z)⁻¹) x y •
      ((erased C p Z x)ᴴ * erased C p Z y)) = 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (L_pos hz).isUnit
  rw [erased,weighted_effect,L_adjoint,Matrix.mul_assoc ((L Z)⁻¹ * _),
    Matrix.nonsing_inv_mul _ hu,Matrix.mul_one,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]
  simp [unit,Matrix.single_apply,ite_smul,ite_and,base_off C p (0,α) (1,β) (show (0 : Color) ≠ 1 by decide)]

theorem erase_sum (hz : ‖Z‖ ≤ 1/2) :
    ∑ x, (erased C p Z x)ᴴ * erased C p Z x =
      ∑ a, (base C p a)ᴴ * base C p a := by
  have he := weighted_effect C p (L Z) 1
  rw [Matrix.one_mul,L_adjoint,L_square hz] at he
  simp only [Matrix.one_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true] at he
  refine he.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [Finset.sum_eq_single a]
  · simp [Γ]
  · intro b _ h
    by_cases hc : a.1 = b.1
    · have hx : a.2 ≠ b.2 := fun e => h (Prod.ext hc e).symm
      simp [Γ,hc,hx]
    · rw [base_off C p a b hc,smul_zero]
  · simp

end QuantumSwitch.Accuracy.Allocation.Physical
