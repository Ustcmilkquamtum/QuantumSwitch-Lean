import Accuracy.Optimal.Precision.MaskFix

/-!
# The two-sided mark produced by the common projection

At the changed site the X restriction occurs on both sides of the
matrix unit. This identity does not move the projection through a mark.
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

open Shared
open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

def clipAt (P : CMatrix (Release k)) (n : (S.staged C a).tapes.End) :=
  S.survivor C a n s * P * S.survivor C a n s

def clippedTape (P : CMatrix (Release k)) :=
  (S.staged C a).conditioned (fun n => atSite s (S.clipAt C a s P n))

def clipped := attach C (S.campaign a)
  (S.clippedTape C a s (aUnit K S.B c e l m)) Z

theorem sandwich (P : CMatrix (Release k)) :
    S.retained C a * leftTape C (S.campaign a) (atSite s P) * S.retained C a =
      S.clippedTape C a s P * S.retained C a := by
  rw [S.retained_eq,← (S.staged C a).conditioned_const,clippedTape,
    conditioned_mul,conditioned_mul,conditioned_mul]
  exact congrArg (S.staged C a).conditioned (funext fun n =>
    Screen.clip (S.survivor C a n) s P (S.survivor_proj C a n))

theorem clipped_eq :
    S.screen C a * S.markA C a c e s l m Z * S.screen C a =
      S.clipped C a c e s l m Z * S.screen C a := by
  simp only [screen,markA,paid,marks,clipped,attach_mul,Matrix.one_mul,Matrix.mul_one,
    sandwich]

theorem clipped_at {v : S.Evidence C a → ℂ} (h : S.screen C a *ᵥ v = v) :
    S.screen C a *ᵥ (S.markA C a c e s l m Z *ᵥ v) = S.clipped C a c e s l m Z *ᵥ v := by
  have ht := congrArg (fun A : CMatrix (S.Evidence C a) => A *ᵥ v)
    (S.clipped_eq C a c e s l m Z)
  simpa only [← Matrix.mulVec_mulVec,h] using ht

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
