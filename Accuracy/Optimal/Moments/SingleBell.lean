import Accuracy.Optimal.Moments.Link

/-! # One local paired transfer costs at most the wire dimension -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def plainGrid {T : Type} (R : Fin k → Fin k → CMatrix T) :=
  link (fun i j => Matrix.single i j (1:ℂ)) R

omit [Fintype H] [DecidableEq H] in
theorem plain_entry (R : Fin k → Fin k → CMatrix H) (i j : Fin k) (u v : H) :
    plainGrid R (i,u) (j,v) = R i j u v := by
  simp [plainGrid,link,Matrix.sum_apply,Matrix.single_apply,ite_and,ite_mul,Finset.sum_ite_irrel]

omit [DecidableEq H] in
theorem plain_bound (R : Fin k → Fin k → CMatrix H) (h : ∀ i j, Bound 1 (R i j)) :
    Bound ((k:ℝ)^2) (plainGrid R) := by
  intro v
  rw [weight_prod,weight_prod v]
  have he (i : Fin k) : (fun u => (plainGrid R *ᵥ v) (i,u)) =
      ∑ j, R i j *ᵥ fun w => v (j,w) := by
    ext
    simp [Matrix.mulVec,dotProduct,plain_entry,Fintype.sum_prod_type,Finset.sum_apply]
  simp_rw [he]
  calc
    _ ≤ ∑ _i : Fin k, (k:ℝ) * (∑ j, weight fun w => v (j,w)) := by
      refine Finset.sum_le_sum fun i _ => (weight_sum_le _ _).trans ?_
      rw [Finset.card_univ,Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (h i j _).trans_eq
        (one_mul _)) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sq,mul_assoc]

namespace Slot
variable (S : Slot k X Y)

open scoped Classical in
theorem d_apply (i j : Data k) (v : S.Wire → ℂ) (a : S.H) (x : Data k) :
    (S.d i j *ᵥ v) (a,x) = if S.active a ∧ x = i then v (a,j) else 0 := by
  by_cases h : S.active a <;> by_cases hx : x = i <;>
    simp [d,Matrix.mulVec,dotProduct,h,hx,ite_and,Fintype.sum_prod_type,ite_mul,
      Finset.sum_ite_irrel]

theorem d_bound (i j : Data k) : Bound 1 (S.d i j) := by
  classical
  intro v
  rw [one_mul]
  rw [weight_prod,weight_prod v]
  simp only [weight,d_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : S.active a
  · simp only [h,true_and,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0),
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact Finset.single_le_sum (f := fun x => ‖v (a,x)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  simp only [h,false_and,ite_false,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
