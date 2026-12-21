import Accuracy.Optimal.Shared.Mixed.Chart

/-! # Direct sums retain the degree bound -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
open Lower Lower.Frame

variable {E I T U : Type} [Fintype E] [Fintype I] [Fintype T] [Fintype U] {n : ℕ}

theorem join_weight (v : I × (T ⊕ U) → ℂ) :
    weight v = weight (fun p : I × T => v (p.1,.inl p.2)) +
      weight (fun p : I × U => v (p.1,.inr p.2)) := by
  simp only [weight,Fintype.sum_prod_type,Fintype.sum_sum_type,Finset.sum_add_distrib]

theorem join_control {G : E → E → CMatrix T} {J : E → E → CMatrix U}
    (hg : Control n G) (hj : Control n J) :
    Control n (fun i j => Matrix.fromBlocks (G i j) 0 0 (J i j)) := by
  intro I _ h t ht hp hr v
  let B := stack h (fun i j => Matrix.fromBlocks (G i j) 0 0 (J i j))
  have hL : (fun p : I × T => (B *ᵥ v) (p.1,.inl p.2)) =
      stack h G *ᵥ (fun p => v (p.1,.inl p.2)) := by
    funext p
    simp [B,stack,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type]
  have hR : (fun p : I × U => (B *ᵥ v) (p.1,.inr p.2)) =
      stack h J *ᵥ (fun p => v (p.1,.inr p.2)) := by
    funext p
    simp [B,stack,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type]
  rw [join_weight,join_weight v,mul_add,hL,hR]
  exact add_le_add (hg h ht hp hr _) (hj h ht hp hr _)

variable [DecidableEq E] [Nonempty E] (P Q : Chart E n)

def join : Chart E n where
  R := Register.of (P.R ⊕ Q.R)
  base := Sum.elim P.base Q.base
  gen i j := Matrix.fromBlocks (P.gen i j) 0 0 (Q.gen i j)
  regular x := by cases x; exact P.regular _; exact Q.regular _
  deriv := by
    intro i j x V
    cases x <;> simp [Fintype.sum_sum_type,P.deriv,Q.deriv]
  adj := by
    intro i j
    rw [Matrix.fromBlocks_conjTranspose,P.adj,Q.adj,conjTranspose_zero,conjTranspose_zero]
  control := join_control P.control Q.control

theorem join_eval (u : P.R → ℂ) (v : Q.R → ℂ) :
    (P.join Q).eval (Sum.elim u v) = fun V => P.eval u V + Q.eval v V := by
  funext V
  change (∑ x : P.R ⊕ Q.R, Sum.elim u v x * Sum.elim P.base Q.base x V) = _
  rw [Fintype.sum_sum_type]
  rfl

theorem eval_zero : P.eval 0 = fun _ => 0 := by
  funext V
  simp [eval]

end QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
