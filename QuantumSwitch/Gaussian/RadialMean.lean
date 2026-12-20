import QuantumSwitch.Gaussian.SquareMean
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The expected positive factor is a scalar matrix -/

open MeasureTheory Matrix QIT QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Gaussian

variable {E K : Type} [Fintype E] [Fintype K] [DecidableEq K]

def meanRadius (E K : Type) [Fintype E] [Fintype K] [DecidableEq K] : Matrix K K ℂ :=
  ∫ x, radiusMat x ∂standard (E × K)

theorem meanRadius_commutes (E : Type) [Fintype E] (U : Frame K) :
    Commute U.val (meanRadius E K) := by
  apply (commute_unitary_iff_star_left_conjugate U.property).mpr
  have hi := radius_integrable E K
  have h := pull_integral (right_rotate U) hi.aestronglyMeasurable
  simp_rw [radiusMat_right] at h
  rw [integral_mul_const_of_integrable (hi.const_mul U.valᴴ),
    integral_const_mul_of_integrable hi] at h
  exact h

theorem scalar_of_unitary {M : Matrix K K ℂ} (h : ∀ U : Frame K, Commute U.val M) :
    ∃ z : ℂ, M = z • (1 : Matrix K K ℂ) := by
  have hc (X : Matrix K K ℂ) : Commute X M := by
    obtain ⟨u,c,he,_⟩ := CStarAlgebra.exists_sum_four_unitary X
    rw [he,commute_iff_eq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul,Matrix.mul_smul,(h (u i)).eq]
  obtain ⟨z,hz⟩ := (Matrix.mem_range_scalar_iff_commute_single' (M := M)).mpr
    (fun i j => hc _)
  exact ⟨z,by rw [← hz]; ext i j; simp [Matrix.scalar_apply,Matrix.one_apply,
    Matrix.diagonal_apply,mul_ite]⟩

def radialTrace (x : E × K → ℂ) : ℝ := (radiusMat x).trace.re

theorem radialTrace_nonneg (x : E × K → ℂ) : 0 ≤ radialTrace x :=
  (radiusMat_nonneg x).posSemidef.trace_nonneg.1

theorem radialTrace_integrable (E K : Type) [Fintype E] [Fintype K] [DecidableEq K] :
    Integrable (radialTrace (E := E) (K := K)) (standard (E × K)) :=
  ((Matrix.traceLinearMap K ℂ ℂ).toContinuousLinearMap.integrable_comp
    (radius_integrable E K)).re

theorem trace_meanRadius (E K : Type) [Fintype E] [Fintype K] [DecidableEq K] :
    Complex.ofReal (∫ x, radialTrace x ∂standard (E × K)) = (meanRadius E K).trace := by
  have h (x : E × K → ℂ) : (radialTrace x : ℂ) = (radiusMat x).trace := by
    apply Complex.ext
    · rfl
    exact (radiusMat_nonneg x).posSemidef.trace_nonneg.2
  rw [← integral_complex_ofReal]
  simp_rw [h]
  exact (Matrix.traceLinearMap K ℂ ℂ).toContinuousLinearMap.integral_comp_comm
    (radius_integrable E K)

theorem meanRadius_scalar (E K : Type) [Fintype E] [Fintype K] [DecidableEq K] [Nonempty K] :
    ∃ a : ℝ, 0 ≤ a ∧ meanRadius E K = (a : ℂ) • (1 : Matrix K K ℂ) ∧
      (∫ x, radialTrace x ∂standard (E × K)) = a * Fintype.card K := by
  obtain ⟨z,hz⟩ := scalar_of_unitary (meanRadius_commutes (K := K) E)
  have he := trace_meanRadius E K
  rw [hz,Matrix.trace_smul,trace_one,smul_eq_mul] at he
  have hk : 0 < (Fintype.card K : ℝ) := by positivity
  let a := (∫ x, radialTrace x ∂standard (E × K)) / Fintype.card K
  have ha : 0 ≤ a := div_nonneg (integral_nonneg radialTrace_nonneg) hk.le
  have ha' : (a : ℂ) = z := by
    unfold a
    rw [Complex.ofReal_div,Complex.ofReal_natCast,he,mul_div_cancel_right₀ _ (by positivity)]
  exact ⟨a,ha,by rw [ha',hz],(div_mul_cancel₀ _ hk.ne').symm⟩

end QuantumSwitch.Gaussian
