import Accuracy.Lower.Encoded.Inventory
import Accuracy.Lower.Encoded.LivePrograms

/-!
# The code-space circuit in chronological order

First collect both banks, then use the two live calls. Every history
uses the same inventory, including a history with too few successes.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT

variable {P : Probability} {k m : ℕ} [NeZero k] {ε : ℝ}

set_option synthInstance.maxSize 4096

def OnCode (P : Probability) (c : SwitchCircuit (Wire k) m m) (ε : ℝ) : Prop :=
  ∀ A B : Active k, CompleteBound (c.output (oracle P 0 A) (oracle P 1 B))
      (qSwitch (oracle P 0 A) (oracle P 1 B)) ε

theorem code_circuit (h₀ : 0 < P.p) (h : P.p ≤ 1/4)
    (read : Channel (View k × Programs k m) (View k)) (hε : 0 ≤ ε)
    (hd : ∀ A B : Active k, CompleteBound (Program.decode read (pairChoi m A B))
      (target (conditional P h) A B) ε) :
    ∃ c : SwitchCircuit (Wire k) (attempts P m+1) (attempts P m+1),
      OnCode P c (2 * Real.exp (-(m:ℝ)/8) + ε) := by
  let n := attempts P m
  let x : View k := (0,(neither,neither),0)
  let r : Programs k m := (fun _ => (0,0),fun _ => (0,0))
  obtain ⟨d,hD⟩ := live_programs h₀ h (firstCall n) (secondCall n)
    (by simp [firstCall,secondCall]) r read
  obtain ⟨c,hc⟩ := two_banks (X := Live k) h₀ h x (QIT.Classical.basisState x)
    (bankA_disjoint n) (bankB_disjoint n) d
  refine ⟨c.castSlots (inventory n),?_⟩
  intro A B
  let F : Names n → Box k := Sum.elim (fun _ => oracle P 0 A) (fun _ => oracle P 1 B)
  have ha : ∀ s ∈ bankA n, F s = oracle P 0 A := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
    rfl
  have hb : ∀ s ∈ bankB n, F s = oracle P 1 B := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
    rfl
  have hx := hc F A B ha hb
  have hy := complete_live h A B (hD F A B rfl rfl (pairChoi m A B)) (hd A B) hε
  have he : (c.castSlots (inventory n)).channel F = c.channel F := by
    apply Wires.channel_eq_of_map_eq
    exact Circuit.run_castSlots _ _ _
  change CompleteBound ((c.castSlots (inventory n)).channel F) _ _
  rw [he]
  refine (hx.trans hy).mono ?_
  rw [card_bankA,card_bankB,two_mul]
  exact add_le_add (add_le_add (miss_attempts h₀ m) (miss_attempts h₀ m)) le_rfl

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
