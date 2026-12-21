import Accuracy.Optimal.Precision.RejectMark
import Accuracy.Optimal.Precision.SiteScreen
import Accuracy.Optimal.Precision.Attach

/-!
# The common output projection

The same physical mask is used for both orientations of the AB
differential. It may be removed from upper bounds by contraction.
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

def priorBank (n : (S.staged C a).tapes.End) (s : Fin q) :=
  (S.beforeA a s).live (Fin.last q) n

def survivor (n : (S.staged C a).tapes.End) (s : Fin q) : CMatrix (Release k) :=
  1 - rejected a (S.priorBank C a n s)

theorem survivor_proj (n : (S.staged C a).tapes.End) (s : Fin q) :
    IsStarProjection (S.survivor C a n s) :=
  (rejected_proj a _).one_sub

theorem reject_proj : IsStarProjection (S.reject C a s) :=
  attach_projection _ _ _ ((S.staged C a).conditioned_proj fun _ =>
    Screen.site_proj s (rejected_proj _ _))

def tested (I : Finset (Fin q)) :=
  (S.staged C a).conditioned (fun n => Screen.cover (S.survivor C a n) I)

def retained := S.tested C a Finset.univ

def mask := S.retained C a ⊗ₖ (1 : CMatrix (Fin k))

def screen := attach C (S.campaign a) (S.retained C a) 1

theorem retained_eq : S.retained C a =
    (S.staged C a).conditioned (fun n => kernel (S.survivor C a n)) := by
  simp only [retained,tested,Screen.cover_univ]

theorem retained_proj : IsStarProjection (S.retained C a) :=
  (S.staged C a).conditioned_proj fun n =>
    Screen.cover_proj _ _ (S.survivor_proj C a n)

theorem mask_adj : (S.mask C a)ᴴ = S.mask C a := by
  rw [mask,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    show (S.retained C a)ᴴ = S.retained C a from (S.retained_proj C a).isSelfAdjoint]

theorem screen_proj : IsStarProjection (S.screen C a) :=
  attach_projection _ _ _ (S.retained_proj C a)

theorem tested_empty : S.tested C a ∅ = 1 := by
  simp only [tested,Screen.cover_empty,conditioned_id]

theorem tested_insert (I : Finset (Fin q)) (h : s ∉ I) :
    S.tested C a (insert s I) = (1 - S.rejectedTape C a s) * S.tested C a I := by
  have he : 1 - S.rejectedTape C a s =
      (S.staged C a).conditioned (fun n => atSite s (S.survivor C a n s)) := by
    ext x y
    simp only [Matrix.sub_apply,rejectedTape,conditioned_entry,survivor,Screen.site_neg,
      priorBank]
    obtain ⟨x,t⟩ := x
    obtain ⟨y,u⟩ := y
    by_cases hu : t = u <;> simp [Matrix.one_apply,hu]
  rw [he,tested,tested,conditioned_mul]
  exact congrArg (S.staged C a).conditioned
    (funext fun n => Screen.cover_insert (S.survivor C a n) _ _ h)

theorem screen_fix {v : Final C (S.campaign a) → ℂ}
    (h : ∀ i, S.reject C a i *ᵥ v = 0) : S.screen C a *ᵥ v = v := by
  change attach C (S.campaign a) (S.tested C a Finset.univ) 1 *ᵥ v = v
  generalize (Finset.univ : Finset (Fin q)) = I
  induction I using Finset.induction_on with
  | empty => rw [tested_empty,attach_one,Matrix.one_mulVec]
  | @insert i I hi ih =>
    rw [tested_insert _ _ _ _ _ hi]
    have he := attach_mul C (S.campaign a) (1-S.rejectedTape C a i) (S.tested C a I) 1 1
    rw [Matrix.one_mul,attach_neg] at he
    rw [← he,← Matrix.mulVec_mulVec,ih,Matrix.sub_mulVec,Matrix.one_mulVec]
    exact sub_eq_self.mpr (h i)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
