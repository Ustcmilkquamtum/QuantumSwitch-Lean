import Accuracy.Optimal.Shared.Mixed.TensorControl

/-! # Tensor presentations multiply the represented functions -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
open Lower Lower.Frame

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {n m : ℕ}
  (P : Chart E n) (Q : Chart E m)

theorem tensor_deriv (i j : E) (x : P.R) (y : Q.R) (V : Haar.Frame E) :
    Haar.D i j (fun W => P.base x W * Q.base y W) V =
      ∑ z : P.R × Q.R, productGen P.gen Q.gen i j z (x,y) * (P.base z.1 V * Q.base z.2 V) := by
  rw [Haar.D_mul i j (P.regular _) (Q.regular _)]
  simp only [P.deriv,Q.deriv,productGen,Matrix.add_apply,Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type,Matrix.one_apply,add_mul,mul_ite,ite_mul,zero_mul,mul_zero,
    mul_one,one_mul,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

def tensor : Chart E (n+m) where
  R := Register.of (P.R × Q.R)
  base x V := P.base x.1 V * Q.base x.2 V
  gen := productGen P.gen Q.gen
  regular x := (P.regular x.1).mul (Q.regular x.2)
  deriv i j x V := tensor_deriv P Q i j x.1 x.2 V
  adj i j := by simp only [productGen,conjTranspose_add,conjTranspose_kronecker,
    conjTranspose_one,P.adj,Q.adj]
  control := tensor_control P.control Q.control

theorem tensor_eval (u : P.R → ℂ) (v : Q.R → ℂ) :
    (P.tensor Q).eval (fun p => u p.1 * v p.2) = fun V => P.eval u V * Q.eval v V := by
  funext V
  change (∑ z : P.R × Q.R, u z.1 * v z.2 * (P.base z.1 V * Q.base z.2 V)) = _
  simp only [Fintype.sum_prod_type,eval,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
