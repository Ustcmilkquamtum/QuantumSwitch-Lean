import QuantumSwitch.QueryComplexity.Switch
import QuantumSwitch.Channels.Testing

/-!
# S2.6. Both inputs must be queried

A single computational-basis input distinguishes a basis interchange from
the identity. The argument also gives the small-dimension constant used
with (6) of the Accuracy Note, for every error strictly below one half.
-/

open QIT
noncomputable section
namespace QuantumSwitch

variable {T : Register} {M N : ℕ} {ε : ℝ}

theorem SwitchCircuit.Exact.simulates {c : SwitchCircuit T M N} (h : c.Exact) :
    c.Simulates 0 := by
  intro A B
  rw [Wires.channel_eq_of_map_eq (h A B)]
  exact CompleteBound.refl _

namespace Paper.Exact

theorem switch_basis_zero (A B : Channel T T) (i j : T) :
    (qSwitch A B).map (Matrix.single (0,i) (0,i) 1) (0,j) (0,j) =
      B.map (A.map (Matrix.single i i 1)) j j := by
  have h : controlBlock (Matrix.single (0,i) (0,i) (1 : ℂ)) 0 0 =
      Matrix.single i i 1 := by
    ext x y
    simp [Matrix.single_apply]
  change controlBlock ((qSwitch A B).map _) 0 0 j j = _
  rw [qSwitch_block_zero, h]

theorem omitted_A (c : SwitchCircuit T 0 N) (A A' B : Channel T T) :
    c.output A B = c.output A' B := by
  apply Wires.channel_eq_of_map_eq
  apply Circuit.run_congr
  rintro (i|j) _
  · exact Fin.elim0 i
  · rfl

theorem omitted_B (c : SwitchCircuit T M 0) (A B B' : Channel T T) :
    c.output A B = c.output A B' := by
  apply Wires.channel_eq_of_map_eq
  apply Circuit.run_congr
  rintro (i|j) _
  · rfl
  · exact Fin.elim0 j

theorem both_queries {c : SwitchCircuit T M N} (h : c.Simulates ε) (hε : ε < 1/2)
    {i j : T} (hne : i ≠ j) : 0 < M ∧ 0 < N := by
  let I := Channel.idChannel T
  let U := Channel.reindex (Equiv.swap i j)
  have h0 : (qSwitch I I).map (Matrix.single (0,i) (0,i) 1) (0,i) (0,i) = 1 := by
    rw [switch_basis_zero (T := T), Circuit.id_apply, Circuit.id_apply]
    simp
  have h1 : U.map (Matrix.single i i 1) i i = 0 := by
    rw [Circuit.reindex_entry]
    simp [hne]
  constructor
  · apply Nat.pos_of_ne_zero
    intro hm
    subst M
    have he := h U I
    rw [omitted_A c U I I] at he
    exact distinguish_inputs hε (0,i) (0,i) h0
      (by rw [switch_basis_zero (T := T), Circuit.id_apply, h1]) (h I I) he
  · apply Nat.pos_of_ne_zero
    intro hn
    subst N
    have he := h I U
    rw [omitted_B c I U I] at he
    exact distinguish_inputs hε (0,i) (0,i) h0
      (by rw [switch_basis_zero (T := T), Circuit.id_apply, h1]) (h I I) he

/-- Lemma S2.6 includes the empty circuit. -/
theorem exact_both_queries {d : ℕ} (hd : 2 ≤ d) {c : SwitchCircuit (.dim d) M N}
    (h : c.Exact) : 0 < M ∧ 0 < N :=
  both_queries h.simulates (by norm_num) (i := (⟨0, by omega⟩ : Fin d))
    (j := (⟨1, by omega⟩ : Fin d)) (by intro e; cases e)

/-- Small-dimension supplement to the asymptotic quadratic lower bound. -/
theorem two_le_Q {d : ℕ} (hd : 2 ≤ d) (hε : ε < 1/2) :
    2 ≤ Q (.dim d) ε := by
  change ((2 : ℕ) : ℕ∞) ≤ minimumCost _
  apply le_minimumCost_iff.mpr
  rintro q ⟨m,n,rfl,c,hc⟩
  obtain ⟨hm,hn⟩ := both_queries hc hε (i := (⟨0, by omega⟩ : Fin d))
    (j := (⟨1, by omega⟩ : Fin d)) (by intro e; cases e)
  omega

end Paper.Exact
end QuantumSwitch
