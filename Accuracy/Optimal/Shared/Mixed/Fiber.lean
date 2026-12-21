import Accuracy.Optimal.Shared.Mixed.Intertwine
import Accuracy.Optimal.Shared.Mixed.Presentation

/-! # Right differentiation on a family of mixed polynomial amplitudes -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Mixed
open Lower Lower.Frame

variable {E I X : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype I]
  {n : ℕ} {t : ℝ} (h : I → I → CMatrix E)

theorem derivative_bound (ht : 0 ≤ t) (hp : Bound (t^2) (block h)) (hr : Bound (t^2) (reverse h))
    {f : Haar.Frame E → I → ℂ} (hf : ∀ i, Mixed n (fun V => f V i)) :
    (∫ V, weight (fun i => ∑ j, ∑ a, ∑ b,
      h i j a b * Haar.D a b (fun W => f W j) V) ∂unitaryHaarMeasure) ≤
      ((n:ℝ)*t)^2 * ∫ V, weight (f V) ∂unitaryHaarMeasure := by
  classical
  obtain ⟨P,u,hu⟩ := simultaneous hf
  have he : f = P.realize u := by
    funext V i
    exact (congrFun (hu i) V).symm
  rw [he]
  simp only [← P.realize_stack,P.realize_iso]
  rw [Matrix.mulVec_mulVec,(P.adjust_commute h).eq,← Matrix.mulVec_mulVec]
  exact P.control h ht hp hr _

variable [DecidableEq X]

def lift (X : Type) [DecidableEq X] (p r : I × X) := if p.2 = r.2 then h p.1 r.1 else 0

def exchange (I X E : Type) : (I × X) × E ≃ (I × E) × X where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X]

omit [DecidableEq E] [Nonempty E] in
theorem lift_block (hp : Bound (t^2) (block h)) : Bound (t^2) (block (lift h X)) := by
  let e := exchange I X E
  have he : block (lift h X) =
      Matrix.of fun p r => (block h ⊗ₖ (1 : CMatrix X)) (e p) (e r) := by
    ext ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩
    by_cases hx : x = y <;> simp [block,lift,e,exchange,Matrix.one_apply,hx]
  rw [he]
  exact hp.tensor_right.permute e e

omit [DecidableEq E] [Nonempty E] in
theorem lift_reverse (hr : Bound (t^2) (reverse h)) : Bound (t^2) (reverse (lift h X)) := by
  let e := exchange I X E
  have he : reverse (lift h X) =
      Matrix.of fun p r => (reverse h ⊗ₖ (1 : CMatrix X)) (e p) (e r) := by
    ext ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩
    by_cases hx : x = y <;> simp [reverse,lift,e,exchange,Matrix.one_apply,hx]
  rw [he]
  exact hr.tensor_right.permute e e

end QuantumSwitch.Accuracy.Optimal.Shared.Mixed
