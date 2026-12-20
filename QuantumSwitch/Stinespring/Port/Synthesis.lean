import QuantumSwitch.Stinespring.Port.Joint
import QuantumSwitch.Circuits.Basic

/-!
# Ordinary-query realization of a port protocol

The same accurate teleportation scheme suffices for both tasks. The
switch uses n ordinary calls to create its program. The joint dilation
provider uses n+1 ordinary calls to supply an exact first use together
with the n processed receivers.
-/

namespace QuantumSwitch.Port

open QIT Matrix Wires

noncomputable section

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {ε : ℝ}
  {M : POVM (Fin n) (Sender T n)} {χ : State (Memory T T n)}

omit [Nonempty T] in
theorem Accurate.q_synthesis (h : Accurate M χ ε) :
    ∃ (R₀ H : Register)
      (U : Channel Unit (TensorPower T n × R₀))
      (V : Channel (TensorPower T n × R₀) H)
      (read : Channel (T × H) T),
      ∀ A B : Channel T T,
        CompleteBound (qSwitch (Program.decode read
          ((V.comp (((A.tensorPower n).prod (Channel.idChannel R₀)).comp U)).applyState
            State.unit)) B) (qSwitch A B) ε := by
  refine ⟨Register.of (Words n T), Register.of (Memory T T n), prepare χ,
    finish T n, retrieve M T, fun A B => ?_⟩
  rw [prepared]
  exact h.switch A B

theorem Accurate.d_synthesis (h : Accurate M χ ε) :
    ∃ (R₀ H : Register)
      (U : Channel T (TensorPower T (n+1) × R₀))
      (V : Channel (TensorPower T (n+1) × R₀) ((T × (T × T)) × H))
      (read : Channel (T × H) (T × (T × T))),
      ∀ (A : Channel T T) (R P : Register) (N : Channel ((T × (T × T)) × R) (T × P)),
        JointErrorAt (DilationLaw.canonicalHaar A) N
          ((read.prod (Channel.idChannel P)).comp
            ((Program.between H N).comp
              ((V.comp (((A.tensorPower (n+1)).prod (Channel.idChannel R₀)).comp U)).prod
                (Channel.idChannel R)))) ε := by
  refine ⟨Register.of (Yoshida.Perm (n+1) × Words n T),
    Register.of (Memory T (T × (T × T)) n), Yoshida.withPre (withInput χ),
    Yoshida.withPost (unbundle T (T × (T × T)) n), retrieve M (T × (T × T)),
    fun A R P N => ?_⟩
  rw [Yoshida.physical]
  exact h.joint_error N (Dilation.canonical A)

end

end QuantumSwitch.Port
