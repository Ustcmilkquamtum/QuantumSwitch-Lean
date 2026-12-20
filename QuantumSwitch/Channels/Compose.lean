import QuantumSwitch.Channels.Wires

/-!
# Composition with arbitrary spectators
-/

namespace QuantumSwitch

open QIT Matrix

noncomputable section

namespace Wires

variable {A B C S : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- Composition and untouched references commute on arbitrary input states. -/
theorem prod_id_comp_applyState (Φ : Channel B C) (Ψ : Channel A B) (ρ : State (A × S)) :
    (((Φ.comp Ψ).prod (Channel.idChannel S)).applyState ρ) =
      (Φ.prod (Channel.idChannel S)).applyState
        ((Ψ.prod (Channel.idChannel S)).applyState ρ) := by
  have h : (Channel.idChannel S).map.comp (Channel.idChannel S).map =
      (Channel.idChannel S).map := by
    apply LinearMap.ext
    intro X
    simp [Channel.idChannel, MatrixMap.ofKraus]
  apply State.ext
  change MatrixMap.kron (Φ.map.comp Ψ.map) (Channel.idChannel S).map ρ.matrix =
    MatrixMap.kron Φ.map (Channel.idChannel S).map
      (MatrixMap.kron Ψ.map (Channel.idChannel S).map ρ.matrix)
  rw [MatrixMap.kron_comp_apply_general, h]

theorem idChannel_map (A : Type) [Fintype A] [DecidableEq A] :
    (Channel.idChannel A).map = LinearMap.id := by
  apply LinearMap.ext
  intro X
  simp [Channel.idChannel, MatrixMap.ofKraus]

/-- Independent channels on separate systems can act in either order. -/
theorem prod_id_commute (Φ : Channel A B) (N : Channel C S) (ρ : State (A × C)) :
    (Φ.prod (Channel.idChannel S)).applyState
      (((Channel.idChannel A).prod N).applyState ρ) =
    ((Channel.idChannel B).prod N).applyState
      ((Φ.prod (Channel.idChannel C)).applyState ρ) := by
  apply State.ext
  change MatrixMap.kron Φ.map (Channel.idChannel S).map
      (MatrixMap.kron (Channel.idChannel A).map N.map ρ.matrix) =
    MatrixMap.kron (Channel.idChannel B).map N.map
      (MatrixMap.kron Φ.map (Channel.idChannel C).map ρ.matrix)
  rw [MatrixMap.kron_comp_apply_general, MatrixMap.kron_comp_apply_general]
  simp only [idChannel_map, LinearMap.comp_id, LinearMap.id_comp]

end Wires

end

end QuantumSwitch
