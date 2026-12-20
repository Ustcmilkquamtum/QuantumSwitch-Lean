import Accuracy.Allocation.Test.HaarXBasic

/-! # Haar orthogonality for linear responses of the opened register -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

open MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def combine (f : Pair I → ℂ) (U : Matrix.unitaryGroup I ℂ) : ℂ :=
  ∑ a, U.val a.1 a.2 * f a

theorem combine_integrable (f : Pair I → ℂ) :
    Integrable (fun U => ‖combine f U‖^2) unitaryHaarMeasure := by
  have h : Continuous (combine f) := continuous_finsetSum _ fun a _ =>
    (continuous_subtype_val.matrix_elem a.1 a.2).mul continuous_const
  exact (h.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem combine_mean (f : Pair I → ℂ) :
    (∫ U, ‖combine f U‖^2 ∂unitaryHaarMeasure) =
      ‖bellScale I‖^2 * ∑ a, ‖f a‖^2 := by
  let G (a b : Pair I) (U : Matrix.unitaryGroup I ℂ) :=
    f a * conj (f b) * (U.val a.1 a.2 * conj (U.val b.1 b.2))
  have hi (a b : Pair I) : Integrable (G a b) unitaryHaarMeasure := by
    exact (Haar.integrable ((continuous_subtype_val.matrix_elem _ _).mul
      (continuous_subtype_val.matrix_elem _ _).star)).const_mul _
  have he (U : Matrix.unitaryGroup I ℂ) :
      (↑(‖combine f U‖^2:ℝ):ℂ) = ∑ a, ∑ b, G a b U := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    unfold combine
    rw [map_sum,sum_mul]
    simp only [mul_sum,map_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold G; ring
  have hj (a b : Pair I) : (∫ U, G a b U ∂unitaryHaarMeasure) =
      if a = b then (Fintype.card I:ℂ)⁻¹ * (‖f a‖:ℂ)^2 else 0 := by
    unfold G
    rw [integral_const_mul,Cut.first_moment]
    simp only [← Prod.ext_iff]
    by_cases h : a = b
    · subst b
      simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]
    simp [h]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hi a b))]
  simp only [integral_finsetSum _ (fun b _ => hi _ b),hj,sum_ite_eq,mem_univ,ite_true]
  rw [bell_norm,← mul_sum]
  push_cast
  rfl

end QuantumSwitch.Accuracy.Allocation.Test
