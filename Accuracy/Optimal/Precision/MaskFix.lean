import Accuracy.Optimal.Precision.Mask
import Accuracy.Optimal.Precision.DirectedRows

/-!
# The common output projection fixes the signal

We also record the stronger fact required for the program estimate:
an arbitrary replacement at a B position preserves every A restriction.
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

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p : Trial K)

abbrev state := (S.capture C a).emit p (source C S.G S.O F)

theorem state_initial : (S.law C a F).filtration.Past 0 (S.state C a F p) := by
  rw [state,capture,(S.staged C a).ordinary S.G S.O F p]
  exact (S.law C a F).initial _

theorem state_mass : weight (S.state C a F p) = 1 :=
  (S.staged C a).field_weight S.G S.O F p

theorem reject_before {v : S.Evidence C a → ℂ}
    (h : (S.law C a F).filtration.Past (atA s) v) :
    S.reject C a s *ᵥ v = 0 :=
  (S.reject_mark C a F s).project_zero (S.reject_proj C a s) h

theorem fixes_state :
    S.screen C a *ᵥ S.state C a F p = S.state C a F p :=
  S.screen_fix C a (fun i => S.reject_before C a F i
    ((S.state_initial C a F p).mono (Nat.zero_le _)))

theorem fixes_B (M : Box k K) :
    S.screen C a *ᵥ ((S.staged C a).insertB S.G S.O F s M *ᵥ S.state C a F p) =
      (S.staged C a).insertB S.G S.O F s M *ᵥ S.state C a F p := by
  apply S.screen_fix C a
  intro i
  have hv := S.state_initial C a F p
  by_cases h : atA i < atB s
  · have he := (S.staged C a).realize_beforeB (S.refuse C a i) S.G S.O F s h M
    rw [← S.realize_reject C a i] at he
    rw [Matrix.mulVec_mulVec,he,← Matrix.mulVec_mulVec,
      S.reject_before C a F i (hv.mono (Nat.zero_le _)),Matrix.mulVec_zero]
  · have hi : atB s + 1 ≤ atA i := by unfold atB atA at *; omega
    apply S.reject_before C a F i
    have ha := ((S.law C a F).siteB s).adapted ((S.staged C a).second M s)
    exact ha.past hi (hv.mono (Nat.zero_le _))

theorem fixes_field :
    Target.latent (S.mask C a) ((S.capture C a).wave S.G S.O p).field =
      ((S.capture C a).wave S.G S.O p).field := by
  apply ContinuousMap.ext
  exact fun w => S.fixes_state C a (frames w) p

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
