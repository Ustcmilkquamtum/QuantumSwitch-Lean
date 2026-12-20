import QuantumSwitch.Channels.CodeSwitch
import QuantumSwitch.Channels.Hybrid
import QuantumSwitch.Circuits.Wrapper
import QuantumSwitch.QueryComplexity.Switch
import QIT.Classical.Bridge

/-!
# Proposition S2.5. Dimension transfer

This construction also transfers arbitrary complete error bounds in the
same direction. The code is used only at the external ports. Every internal
query accepts arbitrary input on the entire larger register.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Paper.Exact

variable {a b : Register} {M N : ℕ} {ε : ℝ}

def restrictTarget (V : ReferenceIsometry a b) (τ : State a) (c : SwitchCircuit b M N) :
    SwitchCircuit a M N :=
  ((Code.lower (a := a) (b := b) V τ c).pre (X := a.controlled)
    ((Channel.idChannel (Fin 2)).prod (Code.encode V))).post (Z := a.controlled)
    ((Channel.idChannel (Fin 2)).prod (Code.decode V τ))

theorem restrictTarget_output (V : ReferenceIsometry a b) (τ : State a)
    (c : SwitchCircuit b M N) (A B : Channel a a) :
    SwitchCircuit.output (restrictTarget (a := a) (b := b) V τ c) A B =
      ((Channel.idChannel (Fin 2)).prod (Code.decode V τ)).comp
        ((c.output (Code.wrap V A) (Code.wrap V B)).comp
          ((Channel.idChannel (Fin 2)).prod (Code.encode V))) := by
  let U : Slots M N → Channel a a := Sum.elim (fun _ => A) (fun _ => B)
  apply Wires.channel_eq_of_map_eq
  change (restrictTarget (a := a) (b := b) V τ c).run (fun s => (U s).map) = _
  rw [restrictTarget, Circuit.run_post, Circuit.run_pre, Code.run_lower (a := a) (b := b)]
  have he : (fun s => (Code.wrap V (U s)).map) =
      (fun s : Slots M N =>
        (Sum.elim (fun _ => Code.wrap V A) (fun _ => Code.wrap V B) s).map) := by
    funext s
    cases s <;> rfl
  rw [he]
  rfl

theorem restrictTarget_simulates (V : ReferenceIsometry a b) (τ : State a)
    {c : SwitchCircuit b M N} (h : c.Simulates ε) :
    SwitchCircuit.Simulates (restrictTarget (a := a) (b := b) V τ c) ε := by
  intro A B
  rw [restrictTarget_output, ← Code.encoded_switch V τ A B]
  exact ((h (Code.wrap V A) (Code.wrap V B)).pre _).post _

theorem restrictTarget_exact (V : ReferenceIsometry a b) (τ : State a)
    {c : SwitchCircuit b M N} (h : c.Exact) :
    SwitchCircuit.Exact (restrictTarget (a := a) (b := b) V τ c) := by
  intro A B
  rw [restrictTarget_output, Wires.channel_eq_of_map_eq (h _ _), Code.encoded_switch]

variable {k d : ℕ}

def inclusion (h : k ≤ d) : ReferenceIsometry (Fin k) (Fin d) :=
  ReferenceIsometry.ofInjective (Fin.castLE h) (Fin.castLE_injective h)

theorem transfer_simulates (hk : 0 < k) (hkd : k ≤ d)
    {c : SwitchCircuit (.dim d) M N} (h : c.Simulates ε) :
    ∃ c' : SwitchCircuit (.dim k) M N, c'.Simulates ε :=
  ⟨_, restrictTarget_simulates (a := .dim k) (b := .dim d)
       (inclusion hkd) (QIT.Classical.basisState (⟨0,hk⟩ : Fin k)) h⟩

/-- S2.5 for every count pair. No positivity assumption is needed. -/
theorem dimension_transfer (hd : 2 ≤ d) {c : SwitchCircuit (.dim d) M N} (h : c.Exact) :
    ∃ c' : SwitchCircuit (.dim 2) M N, c'.Exact :=
  ⟨_, restrictTarget_exact (a := .dim 2) (b := .dim d)
       (inclusion hd) (QIT.Classical.basisState (0 : Fin 2)) h⟩

end QuantumSwitch.Paper.Exact
