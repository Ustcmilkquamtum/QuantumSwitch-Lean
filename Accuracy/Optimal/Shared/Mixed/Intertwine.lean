import Accuracy.Optimal.Shared.Mixed.Isometry

/-! # The matrix of right derivatives descends to the Haar quotient -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
open Lower Lower.Frame

variable {E I : Type} [Fintype E] [DecidableEq E] [Nonempty E] {n : ℕ} (P : Chart E n)
  [Fintype I] (h : I → I → CMatrix E)

omit [Fintype I] in
theorem stack_expand : stack h P.gen =
    ∑ a, ∑ b, (Matrix.of fun i j => h i j a b) ⊗ₖ P.gen a b := by
  ext
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Matrix.of_apply,stack]

theorem adjust_commute [DecidableEq I] :
    Commute (P.adjust I) (stack h P.gen) := by
  rw [P.stack_expand]
  refine Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
  unfold Commute SemiconjBy adjust
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    (P.root_commute a b).eq]

theorem stack_slice (v : I × P.R → ℂ) (i : I) :
    (fun x => (stack h P.gen *ᵥ v) (i,x)) =
      ∑ j, ∑ a, ∑ b, h i j a b • (P.gen a b *ᵥ fun y => v (j,y)) := by
  funext x
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,stack,Matrix.of_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eval_sum {J : Type} [Fintype J] (u : J → P.R → ℂ) (V : Haar.Frame E) :
    P.eval (∑ j, u j) V = ∑ j, P.eval (u j) V := by
  simp only [eval,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem eval_scale (z : ℂ) (u : P.R → ℂ) (V : Haar.Frame E) :
    P.eval (z • u) V = z * P.eval u V := by
  simp only [eval,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem realize_stack (v : I × P.R → ℂ) (V : Haar.Frame E) (i : I) :
    P.realize (stack h P.gen *ᵥ v) V i =
      ∑ j, ∑ a, ∑ b, h i j a b * Haar.D a b (fun W => P.realize v W j) V := by
  rw [realize,P.stack_slice]
  simp only [P.eval_sum,P.eval_scale,realize,P.eval_deriv]

end QuantumSwitch.Accuracy.Optimal.Shared.Mixed.Chart
