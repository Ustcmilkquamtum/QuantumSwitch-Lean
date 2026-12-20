import Accuracy.TwoSidedCorrection.FixedBatch
import Accuracy.TwoSidedCorrection.PhysicalChannel

/-!
# Three fixed-order blocks with the required numbers of ordinary calls
-/

namespace QuantumSwitch.Accuracy.TwoSided

open QIT Routing Program

noncomputable section

set_option synthInstance.maxSize 4096

variable {S : Type} [DecidableEq S] {T X Y : Register} {Ω : Finset S}

def Realized (T : Register) (Ω : Finset S) (X Y : Register)
    (F : Channel T T → Channel X Y) : Prop :=
  ∃ (c : Circuit (Circuit.homPorts S T) X Y Ω) (l : List S),
    Follows c l ∧ ∀ B : Channel T T, c.run (fun _ => B.map) = (F B).map

theorem ordinary_calls (T : Register) (Ω : Finset S) (n : ℕ) (h : Ω.card = n) :
    Realized T Ω (.of (Words n T)) (.of (Words n T)) (fun B => Words.parallel B n) := by
  obtain ⟨c,l,hl,hc⟩ := fixed_batch_size T Ω n h
  let d := (c.pre (X := .of (Words n T)) (Words.pack T n)).post
    (Z := .of (Words n T)) (Words.unpack T n)
  refine ⟨d,l,?_,fun B => ?_⟩
  · unfold d
    apply Follows.post
    apply Follows.pre
    exact hl
  unfold d
  rw [Circuit.run_post, Circuit.run_pre, hc]
  rfl

theorem Realized.surround {F : Channel T T → Channel X Y} (h : Realized T Ω X Y F)
    (I P M : Register) (U : Channel I (X × M)) (V : Channel (Y × M) P) :
    Realized T Ω I P (fun B => V.comp (((F B).prod (Channel.idChannel M)).comp U)) := by
  obtain ⟨c,l,hl,hc⟩ := h
  let d := ((c.withMemory M).pre (X := I) U).post (Z := P) V
  refine ⟨d,l,?_,fun B => ?_⟩
  · unfold d
    apply Follows.post
    apply Follows.pre
    exact hl.memory M
  unfold d
  rw [Circuit.run_post, Circuit.run_pre, Circuit.run_withMemory, hc]
  rfl

theorem early_calls (T : Register) [Nonempty T] (Ω : Finset S) (n : ℕ) (h : Ω.card = n) :
    Realized T Ω T.controlled (.of (Fin 2 × T × EarlyInput n T)) (earlyChannel n) :=
  (ordinary_calls T Ω n h).surround T.controlled (.of (Fin 2 × T × EarlyInput n T))
    (.of (EarlyMemory n T)) (Channel.ofReferenceIsometry (pairs T (Fin 2 × T) n))
    (Channel.ofReferenceIsometry (ReferenceIsometry.ofEquiv (earlyRestore n T)))

theorem late_calls (T E : Register) [Nonempty T] [Nonempty E]
    (Ω : Finset S) (n : ℕ) (h : Ω.card = n + 1) :
    Realized T Ω T (.of (T × LateOutput n T E))
      (fun B => lateChannel n (Yoshida.batch E B (n+1))) := by
  obtain ⟨c,l,hl,hc⟩ := fixed_batch_size T Ω (n+1) h
  let U := Channel.ofReferenceIsometry (packLive T n)
  let V := Channel.ofReferenceIsometry (ReferenceIsometry.ofEquiv (releaseLive n T E))
  let M := Register.of (Yoshida.Perm (n+1) × Words n T)
  let d := ((c.withMemory M).pre (X := T) (Yoshida.withPre U)).post
    (Z := .of (T × LateOutput n T E)) (Yoshida.withPost V)
  refine ⟨d,l,?_,fun B => ?_⟩
  · unfold d
    apply Follows.post
    apply Follows.pre
    exact hl.memory M
  unfold d
  rw [Circuit.run_post, Circuit.run_pre, Circuit.run_withMemory, hc]
  exact congrArg Channel.map (Yoshida.physical B U V)

end

end QuantumSwitch.Accuracy.TwoSided
