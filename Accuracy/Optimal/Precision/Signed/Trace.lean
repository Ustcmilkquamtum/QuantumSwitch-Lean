import Accuracy.Optimal.Precision.Signed.Error
import Accuracy.Optimal.Precision.Survivor

/-! # What remains after one fresh coordinate is traced out -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Gaussian
namespace Double

variable {k K q R : ℕ}

variable {P Q : CMatrix (Fin k)} {c : ℝ}

theorem cut_project (hp : FactorCut P c) : IsStarProjection P := ⟨hp.square,hp.adjoint⟩

theorem cut_trace (hp : FactorCut P c) (hc : c ≤ 1/2) :
    (k:ℝ)/2 ≤ P.trace.re := by
  have h := hp.loss
  rw [← proj_trace (cut_project hp).one_sub,Matrix.trace_sub,Matrix.trace_one,
    Fintype.card_fin,Complex.sub_re,Complex.natCast_re] at h
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k)]

theorem cut_score (hp : FactorCut P c) {u : Fin k → ℂ} (hu : weight u = 1) :
    (Iso.back P (ray u)).trace.re ≤ 1 := by
  rw [Iso.back,Matrix.trace_mul_cycle,hp.adjoint,hp.square,mul_ray_trace]
  refine (energy_mono (cut_project hp).le_one u).trans ?_
  rw [energy_one,hu]

theorem trace_coe {A : CMatrix (Fin k)} (ha : 0 ≤ A) :
    (A.trace.re : ℂ) = A.trace := by
  have h := (Complex.le_def.mp ha.posSemidef.trace_nonneg).2
  apply Complex.ext
  · rfl
  · simpa using h

theorem fold_left (hp : 0 ≤ P) (Q : CMatrix (Fin k)) :
    foldPair 0 (P ⊗ₖ Q) = (P.trace.re / (k:ℝ)) • Q := by
  ext i j
  simp only [fold_entry,xy,ite_true,Matrix.kroneckerMap_apply,← Finset.sum_mul,
    Matrix.smul_apply,Complex.real_smul,Complex.ofReal_div,trace_coe hp,Complex.ofReal_natCast]
  change (k:ℂ)⁻¹ * (P.trace * Q i j) = _
  ring

theorem fold_right (hp : 0 ≤ P) (Q : CMatrix (Fin k)) :
    foldPair 1 (Q ⊗ₖ P) = (P.trace.re / (k:ℝ)) • Q := by
  ext i j
  simp only [fold_entry,xy,one_ne_zero,ite_false,Matrix.kroneckerMap_apply,← Finset.mul_sum,
    Matrix.smul_apply,Complex.real_smul,Complex.ofReal_div,trace_coe hp,Complex.ofReal_natCast]
  change (k:ℂ)⁻¹ * (Q i j * P.trace) = _
  ring

theorem cut_ratio [NeZero k] (hp : FactorCut P c) (hc : c ≤ 1/2)
    {u : Fin k → ℂ} (hu : weight u = 1) :
    (Iso.back P (ray u)).trace.re / (k:ℝ) ≤ 2 / k * (P.trace.re / (k:ℝ)) := by
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((cut_score hp hu).trans ?_) (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ (show 0 < (k:ℝ) by exact_mod_cast NeZero.pos k)]
  linarith [cut_trace hp hc]

theorem back_id (hp : FactorCut P c) : Iso.back P 1 = P := by
  rw [Iso.back,Matrix.mul_one,hp.adjoint,hp.square]


end Double

end QuantumSwitch.Accuracy.Optimal.Precision
