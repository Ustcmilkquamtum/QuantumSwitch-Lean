import Accuracy.Optimal.Precision.Endpoints.Joint

/-! # A sum over the record controlled by the two endpoint projections -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

def stream (k q : ℕ) (c e : Bit) := ∑ s : Fin q, transfer k s c e

variable (c e : Bit)

theorem stream_star : (stream k q c e)ᴴ = stream k q e c := by
  simp only [stream,Matrix.conjTranspose_sum,transfer_star]

theorem crude : Bound ((q:ℝ)^2*k^4) (stream k q c e) := by
  intro v
  rw [stream,Matrix.sum_mulVec]
  have h := weight_sum_le Finset.univ (fun s : Fin q => transfer k s c e *ᵥ v)
  refine h.trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun s _ => transfer_bound s c e v) (by positivity)).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

variable {P Q : CMatrix (Tape k q)} {A : ℝ} (h : GoodTape 1 A P Q)
include h

theorem fits : window Q * stream k q c e * window P = stream k q c e * window P := by
  simp only [stream,transfer,Matrix.mul_sum,Matrix.sum_mul,atom,point,window,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,h.single]

theorem paired [NeZero k] (hA : 0 ≤ A) (w v : EndSpace k q → ℂ)
    (hw : window Q *ᵥ w = w) (hv : window Q *ᵥ v = v) :
    ‖overlap w (stream k q c e *ᵥ v)‖^2 ≤ ((k:ℝ)*A)^2 * weight v * weight w := by
  let f (x : EndSpace k q → ℂ) (s : Fin q) := mag (observe k s *ᵥ x)
  have ht : ‖overlap w (stream k q c e *ᵥ v)‖ ≤ ∑ s, f w s * f v s := by
    rw [stream,Matrix.sum_mulVec,overlap_sum_right]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => supported s c e w v)
  have hb := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f w) (f v)
  simp only [f,mag_sq] at hb
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (hb.trans ?_)
  exact (mul_le_mul (probe_cost h w hw) (probe_cost h v hv)
    (Finset.sum_nonneg fun _ _ => weight_nonneg _)
    (mul_nonneg (by positivity) (weight_nonneg _))).trans_eq (by ring)

theorem on_tape [NeZero k] (hA : 0 ≤ A) (v : EndSpace k q → ℂ)
    (hv : window P *ᵥ v = v) :
    weight (stream k q c e *ᵥ v) ≤ ((k:ℝ)*A)^2 * weight v := by
  have hv' : window Q *ᵥ v = v := by
    have hc : window Q * window P = window P := by
      simp only [window,← Matrix.mul_kronecker_mul,Matrix.one_mul,h.covers]
    rw [← hv,Matrix.mulVec_mulVec,hc]
  have hw : window Q *ᵥ stream k q c e *ᵥ v = stream k q c e *ᵥ v := by
    rw [← hv,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,fits c e h,Matrix.mulVec_mulVec]
  have hh := paired c e h hA _ _ hw hv'
  rw [overlap_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _),sq] at hh
  rcases (weight_nonneg (stream k q c e *ᵥ v)).eq_or_lt with he|he
  · rw [← he]; exact mul_nonneg (sq_nonneg _) (weight_nonneg _)
  exact le_of_mul_le_mul_right hh he


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
