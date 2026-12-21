import Accuracy.Optimal.Shared.Mixed.Fiber

/-!
# A matrix norm estimate for right derivatives of mixed polynomials

Both possible orderings of the differentiated indices enter. Changing
one factor in a conjugate representation reverses their order and
contributes a minus sign. Auxiliary registers remain unrestricted.
-/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower Lower.Frame

variable {E I X : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype I] [Fintype X]
  {n : ℕ} {t : ℝ} (h : I → I → CMatrix E)

theorem mixed_bound_sq (ht : 0 ≤ t)
    (hp : Bound (t^2) (Mixed.block h)) (hr : Bound (t^2) (Mixed.reverse h))
    {f : Haar.Frame E → I × X → ℂ} (hf : ∀ p, Mixed n (fun V => f V p)) :
    (∫ V, weight (fun p : I × X => ∑ j, ∑ a, ∑ b,
      h p.1 j a b * Haar.D a b (fun W => f W (j,p.2)) V) ∂unitaryHaarMeasure) ≤
      ((n:ℝ)*t)^2 * ∫ V, weight (f V) ∂unitaryHaarMeasure := by
  classical
  have he := Mixed.derivative_bound (Mixed.lift h X) ht
    (Mixed.lift_block h hp) (Mixed.lift_reverse h hr) hf
  have he' (p r : I × X) (a b : E) : Mixed.lift h X p r a b =
      if p.2 = r.2 then h p.1 r.1 a b else 0 := by
    unfold Mixed.lift
    split <;> rfl
  simpa only [he',Fintype.sum_prod_type,ite_mul,
    zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true] using he

theorem mixed_bound [DecidableEq I]
    (hp : ‖Mixed.block h‖ ≤ t) (hr : ‖Mixed.reverse h‖ ≤ t)
    {f : Haar.Frame E → I × X → ℂ} (hf : ∀ p, Mixed n (fun V => f V p)) :
    (∫ V, weight (fun p : I × X => ∑ j, ∑ a, ∑ b,
      h p.1 j a b * Haar.D a b (fun W => f W (j,p.2)) V) ∂unitaryHaarMeasure) ≤
      ((n:ℝ)*t)^2 * ∫ V, weight (f V) ∂unitaryHaarMeasure :=
  mixed_bound_sq h ((norm_nonneg _).trans hp)
    ((Bound.of_norm _).mono (pow_le_pow_left₀ (norm_nonneg _) hp _))
    ((Bound.of_norm _).mono (pow_le_pow_left₀ (norm_nonneg _) hr _)) hf

end QuantumSwitch.Accuracy.Optimal.Shared
