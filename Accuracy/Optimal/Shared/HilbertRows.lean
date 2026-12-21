import Accuracy.Optimal.Shared.LayerMeasure

/-! # Squared Hilbert--Schmidt mass and integrated pairings -/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {I J K : Type} [Fintype I] [Fintype J]

def hsMass (M : Matrix I J ℂ) : ℝ := (Mᴴ * M).trace.re

theorem hsMass_nonneg (M : Matrix I J ℂ) : 0 ≤ hsMass M :=
  (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg).1

theorem hsMass_eq (M : Matrix I J ℂ) :
    hsMass M = ∑ i, lengthSq (fun j => M i j) := by
  rw [hsMass,trace,Complex.re_sum]
  simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,
    ← starRingEnd_apply,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,lengthSq]
  exact Finset.sum_comm

theorem hsMass_vec (M : Matrix I J ℂ) :
    hsMass M = Lower.weight (fun p : I × J => M p.1 p.2) := by
  rw [hsMass_eq,Lower.weight,Fintype.sum_prod_type]
  rfl

theorem hsMass_output [DecidableEq J] [Fintype K] (M : Matrix I J ℂ) (B : Matrix K J ℂ) :
    hsMass (M * Bᵀ) ≤ ‖B‖^2 * hsMass M := by
  rw [hsMass_eq,hsMass_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : (fun k => (M * Bᵀ) i k) = B *ᵥ (fun j => M i j) := by
    funext k
    rw [Matrix.mul_apply,mulVec,dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply,mul_comm]
  rw [he]
  exact lengthSq_mv _ _

theorem hsMass_pair (M N : Matrix I J ℂ) :
    2 * (Mᴴ * N).trace.re ≤ hsMass M + hsMass N := by
  have h := hsMass_nonneg (M-N)
  have he : (Nᴴ * M).trace.re = (Mᴴ * N).trace.re := by
    have hx := trace_conjTranspose (Mᴴ * N)
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at hx
    rw [hx,← starRingEnd_apply,Complex.conj_re]
  rw [hsMass,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re,he] at h
  unfold hsMass
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem intMat.trace_re {A : Ω → CMatrix I} (ha : intMat μ A) :
    Integrable (fun x => (A x).trace.re) μ ∧
    (∫ x, (A x).trace.re ∂μ) = (meanMat μ A).trace.re := by
  have he (i : I) : Integrable (fun x => (A x i i).re) μ := (ha i i).re
  simp only [trace,diag_apply,Complex.re_sum,meanMat_apply]
  refine ⟨integrable_finsetSum _ (fun i _ => he i),?_⟩
  rw [integral_finsetSum _ (fun i _ => he i)]
  exact Finset.sum_congr rfl fun i _ => integral_re (ha i i)

theorem intMat.trace_pair {A : Ω → CMatrix I} (ha : intMat μ A)
    (M N : Matrix I J ℂ) :
    Integrable (fun x => (Mᴴ * A x * N).trace.re) μ ∧
    (∫ x, (Mᴴ * A x * N).trace.re ∂μ) = (Mᴴ * meanMat μ A * N).trace.re := by
  have h := ((ha.left Mᴴ).right N).trace_re
  rwa [meanMat_right (ha.left Mᴴ),meanMat_left ha] at h

end QuantumSwitch.Accuracy.Optimal.Shared
