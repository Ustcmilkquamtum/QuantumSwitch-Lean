import QuantumSwitch.Circuits.Named.Positive
import QuantumSwitch.QueryComplexity.Switch
import QuantumSwitch.Channels.Wires

/-!
# The history-indexed switch model and the fixed query costs

The same one-query inventory is used for the restricted cost. Neither
translation pads the number of calls.
-/

open QIT
noncomputable section
namespace QuantumSwitch

abbrev NamedSwitch (T : Register) (M N : ℕ) :=
  Named (fun _ : Slots M N => Ports.endomorphism T)
    T.controlled T.controlled Finset.univ

namespace NamedSwitch

variable {T : Register} {M N : ℕ} {ε : ℝ}

def output (d : NamedSwitch T M N) (A B : Channel T T) :
    Channel (Fin 2 × T) (Fin 2 × T) :=
  d.toCircuit.channel (Sum.elim (fun _ => A) (fun _ => B))

theorem output_map (d : NamedSwitch T M N) (A B : Channel T T) :
    (output d A B).map = d.run (Sum.elim (fun _ => A.map) (fun _ => B.map)) := by
  have e :
      (fun i : Slots M N => (Sum.elim (fun _ => A) (fun _ => B) i).map) =
        Sum.elim (fun _ => A.map) (fun _ => B.map) := by
    funext i
    cases i <;> rfl
  change d.toCircuit.run (fun i => (Sum.elim (fun _ => A) (fun _ => B) i).map) = _
  rw [e, Named.run_toCircuit]

def Exact (d : NamedSwitch T M N) : Prop :=
  ∀ A B : Channel T T, (output d A B).map = (qSwitch A B).map

def Simulates (d : NamedSwitch T M N) (ε : ℝ) : Prop :=
  ∀ A B : Channel T T, CompleteBound (output d A B) (qSwitch A B) ε

theorem of_circuit [Nonempty T] (c : SwitchCircuit T M N) :
    ∃ d : NamedSwitch T M N, d.Positive ∧ ∀ A B : Channel T T,
      output d A B = SwitchCircuit.output c A B := by
  obtain ⟨d,hd,he⟩ := Named.positive_circuit (fun _ => inferInstance) c
  refine ⟨d,hd,fun A B => Wires.channel_eq_of_map_eq ?_⟩
  let F := fun i : Slots M N => (Sum.elim (fun _ => A) (fun _ => B) i).map
  change d.toCircuit.run F = c.run F
  rw [Named.run_toCircuit, Named.run, he, Circuit.test_const]

theorem exact_iff [Nonempty T] :
    (∃ c : SwitchCircuit T M N, c.Exact) ↔
      ∃ d : NamedSwitch T M N, d.Positive ∧ Exact d := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨d,hd,he⟩ := of_circuit c
    exact ⟨d,hd,fun A B => by rw [he]; exact hc A B⟩
  · rintro ⟨d,_,hd⟩
    exact ⟨d.toCircuit,hd⟩

theorem simulates_iff [Nonempty T] :
    (∃ c : SwitchCircuit T M N, c.Simulates ε) ↔
      ∃ d : NamedSwitch T M N, d.Positive ∧ Simulates d ε := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨d,hd,he⟩ := of_circuit c
    exact ⟨d,hd,fun A B => by rw [he]; exact hc A B⟩
  · rintro ⟨d,_,hd⟩
    exact ⟨d.toCircuit,hd⟩

theorem cost [Nonempty T] :
    Q T ε = minimumCost (fun q => ∃ M N : ℕ, M + N = q ∧
      ∃ d : NamedSwitch T M N, d.Positive ∧ Simulates d ε) := by
  unfold Q SwitchFeasible
  simp only [simulates_iff]

theorem cost_one [Nonempty T] :
    Qone T ε = minimumCost (fun q => ∃ M : ℕ, M + 1 = q ∧
      ∃ d : NamedSwitch T M 1, d.Positive ∧ Simulates d ε) := by
  unfold Qone OneFeasible
  simp only [simulates_iff]

end NamedSwitch
end QuantumSwitch
