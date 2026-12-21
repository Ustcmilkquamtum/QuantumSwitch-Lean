import Accuracy.Optimal.Precision.TraceSplit
import Accuracy.Optimal.Precision.Reference
import Accuracy.Optimal.Precision.Coherence

/-!
# Bell experiments with the inaccessible recordings inserted

All logical probes use a common implementation of the padded comb.
The recording isometry is the same for every branch of the probe.
This file identifies each decoded output with a measurement on the
chain used in the selected-word estimates.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 750000

variable {q : ℕ}

abbrev RefWire (k K : ℕ) := (Device k K).controlled.tensor (Register.dim k)
abbrev BellDeck (C : Circuit k K (2*q)) :=
  Deck (Device k K) (RefWire k K) (RefWire k K) C.env q

structure Experiment (C : Circuit k K (2*q)) where
  deck : BellDeck C
  exact_amp : ∀ A e, deck.amp A e = C.amp A e ⊗ₖ (1 : CMatrix (Fin k))

theorem experiment_of_comb (C : Circuit k K (2*q)) : Nonempty (Experiment C) := by
  obtain ⟨P,hP⟩ := deck_of_comb C
  exact ⟨P.attach (Register.dim k),fun A e =>
    (P.attach_amp _ A e).trans (congrArg (fun D => D ⊗ₖ (1 : CMatrix (Fin k))) (hP A e))⟩

namespace Experiment

variable {C : Circuit k K (2*q)} (S : Experiment C) (R : Recording k K q)
  (d : R.live 0) (p : Trial K)

def start : R.initialSpace S.deck → ℂ :=
  R.start S.deck d (S.deck.first *ᵥ input k p)

theorem start_weight [NeZero k] : weight (S.start R d p) = 1 := by
  have h : weight (S.deck.first *ᵥ input k p) = 1 :=
    (iso_weight S.deck.first_iso _).trans (initial_weight _ _ _)
  rw [start, weight_prod_right]
  simpa [Recording.start,Matrix.one_apply,weight,mul_ite,apply_ite (‖·‖),ite_pow,
    Finset.sum_ite_irrel] using h

theorem act (D : Fin (2*q) → Box k K) (h : Fin (2*q) → Env k K)
    (e : C.env) :
    S.deck.last e *ᵥ S.deck.ray (fun s => D (timeA s)) (fun s => D (timeB s))
      (S.deck.first *ᵥ input k p) (Fin.last q) (pairs _ q h) =
      runVec (physical C D) (input k p) (h,e) := by
  exact (S.deck.ray_amp D h (input k p) e).trans
    (congrArg (fun B : CMatrix (External k K) => B *ᵥ input k p)
      (S.exact_amp (fun t => D t (h t)) e))

variable [NeZero k] [NeZero K]

theorem ray_source (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (h : Fin (2*q) → Env k K) (e : C.env) :
    S.deck.last e *ᵥ S.deck.ray (fun _ => boxA G O F) (fun _ => boxB F)
      (S.deck.first *ᵥ input k p) (Fin.last q) (pairs _ q h) =
      runVec (source C G O F) (input k p) (h,e) := by
  have ha (s : Fin q) : fills G O F (timeA s) = boxA G O F := by
    simp [fills,timeA]
  have hb (s : Fin q) : fills G O F (timeB s) = boxB F := by
    simp [fills,timeB]
  simpa only [ha,hb,source] using S.act p (fills G O F) h e

end Experiment

namespace Recording

variable (R : Recording k K q) (d : R.live 0)

abbrev End := R.live (Fin.last q)
abbrev Archive := Tape k q × R.End

/-- A fixed isometry on the environment of the padded circuit. -/
def write : Matrix R.Archive (Fin (2*q) → Env k K) ℂ :=
  Iso.perm (R.privateMatrix (Fin.last q) d) (Equiv.refl _) (pairs _ q)

theorem write_iso : (R.write d)ᴴ * R.write d = 1 :=
  Iso.perm_iso (R.privateMatrix_iso _ d) _ _

variable {E Z : Type}

def store (v : ((Fin (2*q) → Env k K) × E) × Z → ℂ)
    (p : Tape k q × R.End × E × Z) : ℂ :=
  ∑ h, R.write d (p.1,p.2.1) h * v ((h,p.2.2.1),p.2.2.2)

end Recording

end QuantumSwitch.Accuracy.Optimal.Precision
