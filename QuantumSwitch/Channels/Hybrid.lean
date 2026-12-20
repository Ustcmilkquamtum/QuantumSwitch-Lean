import QuantumSwitch.Channels.CompleteBound
import QuantumSwitch.Channels.Compose

/-!
# Error bounds for circuits with a memory

All bounds are uniform over finite spectator systems. Composition with a fixed
channel is contractive. Appending an untouched memory is harmless even when it
is entangled with a spectator retained by the user.
-/

namespace QuantumSwitch

open QIT Matrix

noncomputable section

variable {A B C D R S : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

namespace Wires

/-- Combine the memory R and the external spectator S into one register. -/
theorem prod_id_assoc_applyState (Φ : Channel A B) (ρ : State ((A × R) × S)) :
    ((Φ.prod (Channel.idChannel R)).prod (Channel.idChannel S)).applyState ρ =
      (Channel.reindex (Equiv.prodAssoc B R S).symm).applyState
        ((Φ.prod (Channel.idChannel (R × S))).applyState (ρ.reindex (Equiv.prodAssoc A R S))) := by
  rw [Channel.reindex_applyState]
  apply State.ext
  ext ⟨⟨b,r⟩,s⟩ ⟨⟨b',r'⟩,s'⟩
  change MatrixMap.kron (MatrixMap.kron Φ.map (Channel.idChannel R).map)
      (Channel.idChannel S).map ρ.matrix ((b,r),s) ((b',r'),s') =
    MatrixMap.kron Φ.map (Channel.idChannel (R × S)).map
      (ρ.reindex (Equiv.prodAssoc A R S)).matrix (b,r,s) (b',r',s')
  rw [MatrixMap.kron_idChannel_apply_slice, MatrixMap.kron_idChannel_apply_slice]
  exact MatrixMap.kron_idChannel_apply_slice Φ.map
    (ρ.matrix.submatrix (fun p => (p,s)) (fun p => (p,s'))) (b,r) (b',r')

end Wires

namespace CompleteBound

variable {Φ Ψ Ω : Channel A B} {Γ Δ : Channel B C} {ε δ : ℝ}

theorem refl (Φ : Channel A B) : CompleteBound Φ Φ 0 := by
  intro S _ _ ρ
  exact (State.normalizedTraceDistance_self _).le

theorem symm (h : CompleteBound Φ Ψ ε) : CompleteBound Ψ Φ ε := by
  intro S _ _ ρ
  rw [State.normalizedTraceDistance_comm]
  exact h S ρ

theorem trans (h : CompleteBound Φ Ψ ε) (k : CompleteBound Ψ Ω δ) :
    CompleteBound Φ Ω (ε + δ) := by
  intro S _ _ ρ
  exact (State.normalizedTraceDistance_triangle _ _ _).trans (add_le_add (h S ρ) (k S ρ))

theorem post (h : CompleteBound Φ Ψ ε) (F : Channel B C) :
    CompleteBound (F.comp Φ) (F.comp Ψ) ε := by
  intro S _ _ ρ
  rw [Wires.prod_id_comp_applyState, Wires.prod_id_comp_applyState]
  exact (Channel.normalizedTraceDistance_applyState_le _ _ _).trans (h S ρ)

theorem pre (h : CompleteBound Φ Ψ ε) (F : Channel D A) :
    CompleteBound (Φ.comp F) (Ψ.comp F) ε := by
  intro S _ _ ρ
  rw [Wires.prod_id_comp_applyState, Wires.prod_id_comp_applyState]
  exact h S _

/-- Insert the implemented outer channel on the ideal intermediate output. -/
theorem comp (h : CompleteBound Γ Δ δ) (k : CompleteBound Φ Ψ ε) :
    CompleteBound (Γ.comp Φ) (Δ.comp Ψ) (ε + δ) :=
  (k.post Γ).trans (h.pre Ψ)

theorem prod_id (h : CompleteBound Φ Ψ ε) (R : Type) [Fintype R] [DecidableEq R] :
    CompleteBound (Φ.prod (Channel.idChannel R)) (Ψ.prod (Channel.idChannel R)) ε := by
  intro S _ _ ρ
  rw [Wires.prod_id_assoc_applyState, Wires.prod_id_assoc_applyState]
  exact (Channel.normalizedTraceDistance_applyState_le _ _ _).trans (h (R × S) _)

/-- The late call may see the complete output of the early one via an
arbitrary joint operation on the first output and the retained memory. -/
theorem two_uses {Ξ Υ : Channel C D} (h : CompleteBound Φ Ψ ε) (k : CompleteBound Ξ Υ δ)
    (M : Channel (B × R) (C × S)) :
    CompleteBound
      ((Ξ.prod (Channel.idChannel S)).comp (M.comp (Φ.prod (Channel.idChannel R))))
      ((Υ.prod (Channel.idChannel S)).comp (M.comp (Ψ.prod (Channel.idChannel R))))
      (ε + δ) :=
  (k.prod_id S).comp ((h.prod_id R).post M)

/-- The two uses can be of a rectangular channel. The intervention may
prepare the second input from memory and the first output. -/
theorem repeated (h : CompleteBound Φ Ψ ε) (M : Channel (B × R) (A × S)) :
    CompleteBound
      ((Φ.prod (Channel.idChannel S)).comp (M.comp (Φ.prod (Channel.idChannel R))))
      ((Ψ.prod (Channel.idChannel S)).comp (M.comp (Ψ.prod (Channel.idChannel R))))
      (ε + ε) :=
  h.two_uses h M

end CompleteBound

end

end QuantumSwitch
