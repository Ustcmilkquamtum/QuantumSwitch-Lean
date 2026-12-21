import Accuracy.Optimal.Precision.SignalEquation

/-!
# The calibrated one-test signal

The identity holds separately for every tuple of public frames and
every choice of private metric.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
open Moments
variable {q R : ℕ}

namespace Recording

variable (P : Recording k K q) (E : Register)

/-- The operator called S in the note. Each term contains both normalized Bell contractions. -/
def singleTest (B : ℝ) : CMatrix (P.Output E) :=
  ((k:ℂ)⁻¹)^2 • ∑ s : Fin q, P.transfer E B s

theorem singleTest_pair (B : ℝ) (u v : P.Output E → ℂ) :
    overlap u (P.singleTest E B *ᵥ v) =
      ((k:ℂ)⁻¹)^2 * ∑ s : Fin q, overlap u (P.transfer E B s *ᵥ v) := by
  rw [singleTest,Matrix.smul_mulVec,Matrix.sum_mulVec,overlap_smul_right,overlap_sum_right]

end Recording

namespace Setting

variable [NeZero k] [NeZero K] (S : Setting k K q R) (C : Circuit k K (2*q))

def probe (a : Tag K) (u v : Vector C) : ℂ :=
  overlap ((S.campaign a).store (S.start a) u)
    ((S.campaign a).singleTest C.env S.B *ᵥ (S.campaign a).store (S.start a) v)

def ref (F : Frames k K) (c : Bit) := f C S.G S.O F (0,0) c

def oriented (F : Frames k K) (a : Tag K) (c : Bit) :=
  endpoint (orient S.O a c) (S.ref C F c)

def response (F : Frames k K) (a : Tag K) :=
  S.probe C a (S.oriented C F a 0) (S.oriented C F a 1)

theorem total_response (F : Frames k K) :
    ∑ a : Tag K, S.response C F a = (K:ℂ)^2 * Prior.rawSignal C S.O F S.G := by
  have he (a : Tag K) : S.response C F a =
      ((k:ℂ)⁻¹)^2 * ∑ s : Fin q,
        S.oneSignal C (S.oriented C F a 0) (S.oriented C F a 1) a s :=
    Recording.singleTest_pair _ _ _ _ _
  simp_rw [he]
  rw [← Finset.mul_sum,Finset.sum_comm]
  have hh (s : Fin q) := S.oneSignal_average C (S.ref C F 0) (S.ref C F 1) s
  simp only [oriented,hh,← Finset.mul_sum]
  rw [Prior.rawSignal,mul_left_comm]
  simp only [even_reindex]
  refine congrArg ((K:ℂ)^2 * ·) (congrArg (((k:ℂ)⁻¹)^2 * ·) ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem normalized (F : Frames k K) :
    Prior.rawSignal C S.O F S.G = ((K:ℂ)^2)⁻¹ * ∑ a, S.response C F a := by
  rw [S.total_response C F,inv_mul_cancel_left₀ (pow_ne_zero 2 (by exact_mod_cast NeZero.ne K))]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
