import Accuracy.Blocks.Exchange
import QuantumSwitch.Circuits.Relabel

/-! # Relabelling a circuit of arbitrary adaptive query order -/

open QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Cut

variable {T : Register} {M N : ℕ} {ε : ℝ} {c : SwitchCircuit T M N}

theorem exchange (h : c.Simulates ε) :
    ∃ d : SwitchCircuit T N M, d.Simulates ε := by
  let e : Slots N M ≃ Slots M N := Equiv.sumComm _ _
  have he : (Finset.univ : Finset (Slots M N)) = Finset.univ.map e.toEmbedding := by
    ext i
    simp
  obtain ⟨d,hd⟩ := Circuit.relabel c e.toEmbedding he
  refine ⟨Blocks.exchange d,Blocks.exchange_simulates ?_⟩
  intro A B
  have hp : process (other label) d A B = c.output A B := by
    apply Wires.channel_eq_of_map_eq
    rw [← Blocks.process_direct,process_map,process_map]
    have hf : fill (other label) A B =
        (fun s : Slots N M => fill (label (M := M) (N := N)) A B (e s)) := by
      funext s
      cases s <;> rfl
    rw [hf]
    exact hd _
  rw [hp]
  exact h A B

theorem by_order {b : ℝ}
    (h : ∀ {M N : ℕ} (c : SwitchCircuit T M N), N ≤ M → c.Simulates ε →
      b ≤ (M:ℝ) * N * Real.sqrt ε) (hs : c.Simulates ε) :
    b ≤ (M:ℝ) * N * Real.sqrt ε := by
  rcases le_total N M with hle | hle
  · exact h c hle hs
  · obtain ⟨d,hd⟩ := exchange hs
    rw [mul_comm (M:ℝ)]
    exact h d hle hd

end QuantumSwitch.Accuracy.Allocation
