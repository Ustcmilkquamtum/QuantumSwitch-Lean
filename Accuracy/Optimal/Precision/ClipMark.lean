import Accuracy.Optimal.Precision.MaskClip

/-!
# Orthogonality after the AB output restriction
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

namespace Filtration.Mark

variable {X : Type} [Fintype X] [DecidableEq X] {F : Filtration X}
    {s : ℕ} {A Q : CMatrix X}

theorem reject_cut (hq : F.Mark s Q) (h : IsStarProjection Q) : Q * F.cut s = 0 := by
  ext i j
  have hv : F.Past s (fun x => F.cut s x j) := by
    funext v
    exact congrArg (fun R : CMatrix X => R v j) (F.nest s s le_rfl)
  exact congrFun (hq.project_zero h hv) i

theorem compress (ha : F.Mark s A) (hq : F.Mark s Q) (h : IsStarProjection Q) :
    F.Mark s ((1-Q) * A * (1-Q)) := by
  have hl : F.Local (s+1) (1-Q) := by
    intro i hi
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hq.after i hi]
  refine ⟨(hl.mul ha.after).mul hl,?_⟩
  have h1 := hq.reject_cut h
  have h2 : F.cut s * Q = 0 := by
    simpa only [Matrix.conjTranspose_mul,F.self,show Qᴴ = Q from h.isSelfAdjoint,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose h1
  change F.cut s * ((1-Q)*A*(1-Q)) * F.cut s = 0
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_sub (F.cut s),Matrix.mul_one,
    h2,sub_zero,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,h1,sub_zero]
  exact ha.blind

end Filtration.Mark

namespace Screen

theorem pair_mul {q : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (s : Fin q) (A B : CMatrix T) :
    atSite s A * atSite s B = atSite s (A*B) := by
  rw [← atSite_lone,← atSite_lone,← atSite_lone,kernel_comp]
  refine congrArg kernel (funext fun i => ?_)
  by_cases he : i = s <;> simp [lone,he]

end Screen

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem live_at :
    1 - S.rejectedTape C a s =
      (S.staged C a).conditioned (fun n => atSite s (S.survivor C a n s)) := by
  have h := S.tested_insert C a s ∅ (by simp)
  rw [S.tested_empty,Matrix.mul_one] at h
  rw [← h,tested]
  refine congrArg (S.staged C a).conditioned (funext fun n => ?_)
  rw [Screen.cover_insert _ _ _ (by simp),Screen.cover_empty,Matrix.mul_one]

theorem one_sandwich (P : CMatrix (Release k)) :
    (1 - S.rejectedTape C a s) * leftTape C (S.campaign a) (atSite s P) *
      (1 - S.rejectedTape C a s) = S.clippedTape C a s P := by
  rw [S.live_at,← (S.staged C a).conditioned_const,clippedTape,
    conditioned_mul,conditioned_mul]
  simp only [Screen.pair_mul,clipAt]

theorem one_clip :
    (1 - S.reject C a s) * S.markA C a c e s l m Z * (1 - S.reject C a s) =
      S.clipped C a c e s l m Z := by
  simp only [reject,← attach_neg,markA,paid,marks,clipped,attach_mul,Matrix.one_mul,
    Matrix.mul_one,one_sandwich]

theorem clip_mark (h : c ≠ e) :
    (S.law C a F).filtration.Mark (atA s) (S.clipped C a c e s l m Z) := by
  rw [← one_clip]
  exact (S.mark_left C a F c e s l m Z h).compress
    (S.reject_mark C a F s) (S.reject_proj C a s)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
