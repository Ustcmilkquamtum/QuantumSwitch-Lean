import Accuracy.Optimal.Moments.Link

/-! # Exposing a fresh scalar wire at the front of the slot -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

theorem matrixUnits_entry (L M : Matrix Y (more k X) ℂ) (i j : Fin k) (x y : Y) :
    (L * matrixUnits X i j * Mᴴ) x y = ∑ w : X, L x (i,w) * conj (M y (j,w)) := by
  simp [matrixUnits,Matrix.mul_apply,Matrix.single_apply,Matrix.one_apply,Fintype.sum_prod_type,
    ite_and,mul_ite,ite_mul,Finset.sum_ite_irrel]

namespace Slot
variable (S : Slot k X Y)

abbrev FrontReg := Register.of S.Front
abbrev Hidden := Register.of S.Hide

def visible (c e : Bit) (i j : Fin k) : CMatrix S.Front :=
  (1 : CMatrix (Release k)) ⊗ₖ S.d (c,i) (e,j)

open scoped Classical in
def socket (c : Bit) : Matrix S.Front (Fin k × S.Hide) ℂ :=
  Matrix.of fun p q => if S.active p.2.1 ∧ p.2.2 = (c,q.1) ∧ (p.1,p.2.1) = q.2 then 1 else 0

open scoped Classical in
theorem socket_apply (c : Bit) (v : Fin k × S.Hide → ℂ) (r : Release k) (s : S.H) (e : Bit)
    (i : Fin k) :
    (S.socket c *ᵥ v) (r,s,e,i) = if S.active s ∧ e = c then v (i,r,s) else 0 := by
  by_cases ha : S.active s <;> by_cases he : e = c <;>
    simp [socket,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,ha,he,ite_and,ite_mul,
      Finset.sum_ite_irrel]

theorem socket_bound (c : Bit) : Bound 1 (S.socket c) := by
  classical
  intro v
  rw [one_mul,weight_prod,weight_prod_right v]
  simp only [weight,Fintype.sum_prod_type,socket_apply]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
  by_cases ha : S.active s
  · simp [ha,apply_ite norm,ite_pow,Finset.sum_ite_irrel]
  simp [ha]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem visible_eq (c e : Bit) (i j : Fin k) :
    S.visible c e i j = S.socket c * matrixUnits S.Hidden i j * (S.socket e)ᴴ := by
  classical
  ext ⟨r,s,a,u⟩ ⟨t,w,b,v⟩
  rw [matrixUnits_entry (X := S.Hidden) (Y := S.FrontReg)]
  by_cases ha : S.active s
  · by_cases hr : r = t
    · subst t
      by_cases hw : s = w
      · subst w
        simp [visible,d,socket,ha,ite_and,apply_ite (starRingEnd ℂ),
          mul_ite,Finset.sum_ite_irrel,eq_comm,and_comm]
        split_ifs <;> rfl
      simp [visible,d,socket,hw,ha,ite_and,apply_ite (starRingEnd ℂ),mul_ite,
        Finset.sum_ite_irrel]
    simp [visible,hr,socket,ha,ite_and,apply_ite (starRingEnd ℂ),
      mul_ite,Finset.sum_ite_irrel]
  simp [visible,d,socket,ha]

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
