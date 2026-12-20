import Accuracy.Allocation.Test.HaarPhaseBasic
import Accuracy.Allocation.Test.Ideal

/-!
# Continuous first Fourier coefficient of a polarized matrix

The four-point extraction used in the finite proof equals twice this
coefficient. The factor of two cancels the normalization of the two arms.
-/

open Matrix QIT MeasureTheory Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
open Score Physical Blocks

variable {X : Type} [Fintype X] [DecidableEq X]

def firstMode (F : ℂ → CMatrix X) : CMatrix X :=
  ∫ z : Circle, conj (z:ℂ) • F z ∂circleLaw

theorem mode_integrable (F : ℂ → CMatrix X) (hf : Continuous F) :
    Integrable (fun z : Circle => conj (z:ℂ) • F z) circleLaw := by
  have hc : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
  exact circle_integrable (hc.star.smul (hf.comp hc))

theorem mode_odd (F : ℂ → CMatrix X) (hf : Continuous F) :
    (∫ z : Circle, conj (z:ℂ) • (F z - F (-(z:ℂ))) ∂circleLaw) =
      (2:ℂ) • firstMode F := by
  obtain ⟨q,hq⟩ := odd_rotation (show 0 < 1 by decide)
  rw [pow_one] at hq
  have hr := integral_mul_left_eq_self (μ := circleLaw)
    (fun z : Circle => conj (z:ℂ) • F z) q
  simp only [Circle.coe_mul,hq,neg_one_mul,map_neg,neg_smul,integral_neg] at hr
  have hn := mode_integrable (fun z => F (-z)) (hf.comp continuous_id.neg)
  simp_rw [smul_sub]
  rw [integral_sub (mode_integrable F hf) hn,sub_eq_add_neg,hr,two_smul]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem continuous_interference (a b c d : Ket X) :
    Continuous (interference a b c d) := by
  unfold interference
  fun_prop

theorem mode_interference (a b c d : Ket X) :
    firstMode (interference a b c d) = (2:ℂ)⁻¹ • (b * cᴴ) := by
  have hr := mode_odd (interference a b c d) (continuous_interference a b c d)
  have he (z : Circle) :
      conj (z:ℂ) • (interference a b c d z - interference a b c d (-(z:ℂ))) =
        b*cᴴ + conj ((z:ℂ)^2) • (a*dᴴ) := by
    rw [odd_part,Complex.star_def,smul_add,smul_smul,circle_mul,one_smul,smul_smul,map_pow,sq]
  have hz := mean_power (show 0 < 2 by decide)
  have hi : Integrable (fun z : Circle => conj ((z:ℂ)^2) • (a*dᴴ)) circleLaw := by
    have hc : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
    exact circle_integrable ((hc.pow 2).star.smul continuous_const)
  simp_rw [he] at hr
  rw [integral_add (integrable_const _) hi,integral_smul_const,integral_conj,hz,
    map_zero,zero_smul,add_zero,integral_const,probReal_univ,one_smul] at hr
  rw [hr,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem mode_sum {J : Type} [Fintype J] (F : J → ℂ → CMatrix X) (h : ∀ j, Continuous (F j)) :
    firstMode (fun z => ∑ j, F j z) = ∑ j, firstMode (F j) := by
  simp only [firstMode,Finset.smul_sum]
  exact integral_finsetSum _ fun j _ => mode_integrable _ (h j)

end QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
