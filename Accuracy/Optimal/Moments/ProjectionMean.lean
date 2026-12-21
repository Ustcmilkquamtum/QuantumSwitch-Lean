import Accuracy.Optimal.Moments.ProjectionCost

/-! # Taking the first moment costs no additional factor -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

omit [NeZero k] in
theorem read_compress (u : Axes k) (hne : c ≠ e) (ξ : Packed L k q X) :
    weight (liftOp X ((mix u L q).paired c e) *ᵥ ξ) ≤
      ∫ x, readCost u c e ξ 1 x ∂standard (Data k × Data k) := by
  let w : Packed L k q X := liftOp X ((mix u L q).paired c e) *ᵥ ξ
  let f (x : Sample k) := (overlap (observed w x)
    (liftOp X (shot u L q c e x) *ᵥ observed ξ x)).re
  have hf : (∫ x, f x ∂standard (Data k × Data k)) = weight w := by
    exact (compress_pair u hne ξ w).2.trans
      (congrArg Complex.re (overlap_self w) |>.trans (Complex.ofReal_re _))
  have he (x : Sample k) : 2*f x ≤ readWeight w x + readCost u c e ξ 1 x := by
    let y := liftOp X (shot u L q c e x) *ᵥ observed ξ x
    have hh : f x ≤ mag (observed w x) * mag y := (Complex.re_le_norm _).trans (mag_overlap _ _)
    rw [readCost,pow_one,readWeight,← mag_sq,← mag_sq]
    change 2*f x ≤ mag (observed w x)^2 + mag y^2
    nlinarith only [hh,sq_nonneg (mag (observed w x)-mag y)]
  have h₁ := (observed_total w).1
  have h₂ := (readIntegral u c e ξ 1).1
  have hx := integral_mono ((compress_pair u hne ξ w).1.const_mul (2:ℝ)) (h₁.add h₂) he
  change (∫ x, 2*f x ∂standard (Data k × Data k)) ≤
    (∫ x, readWeight w x + readCost u c e ξ 1 x ∂standard (Data k × Data k)) at hx
  rw [integral_const_mul,hf,integral_add h₁ h₂,(observed_total w).2] at hx
  change weight w ≤ _
  linarith

end QuantumSwitch.Accuracy.Optimal.Moments
