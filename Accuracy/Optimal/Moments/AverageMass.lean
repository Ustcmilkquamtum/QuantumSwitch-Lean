import Accuracy.Optimal.Moments.Spherical

/-! # Exact reconstruction of column mass from a finite common set of directions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {k n m : ℕ} [NeZero k]

namespace Column.Average
variable (P : Average k n)

omit [NeZero k] [DecidableEq V] in
theorem term_mean (u : (Fin n → Fin k) → V → ℂ) (f g : Fin n → Fin k) :
    (∫ z, term u f g z ∂standard (Fin k)) =
      (n.factorial:ℂ) * symDimension k n *
        ∑ t, (P.prob t:ℂ) * term u f g (P.value t) := by
  change (∫ z, mixedCoeff f g z * overlap (u f) (u g) ∂standard (Fin k)) = _
  rw [integral_mul_const,P.exactRule,mul_assoc,Finset.sum_mul]
  simp only [term,mixedCoeff,mul_assoc]

omit [NeZero k] in
theorem mass_identity (A : Fin k → CMatrix V) (hc : ∀ i j, Commute (A i) (A j)) (v : V → ℂ) :
    mass A n v = symDimension k n *
      ∑ t, P.prob t * weight (random A (P.value t) ^ n *ᵥ v) := by
  apply mul_left_cancel₀ (show (n.factorial:ℝ) ≠ 0 by positivity)
  rw [← wick A hc]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul,random_weight]
  let u (f : Fin n → Fin k) := word A f *ᵥ v
  rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => term_integrable u f g]
  simp_rw [integral_finsetSum _ fun g _ => term_integrable u _ g,P.term_mean]
  simp only [← Finset.mul_sum,Complex.ofReal_natCast,mul_assoc]
  congr 2
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    arg 2; ext; rw [Finset.sum_comm]

end Column.Average

end QuantumSwitch.Accuracy.Optimal.Moments
