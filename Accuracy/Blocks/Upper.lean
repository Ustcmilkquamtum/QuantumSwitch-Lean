import Accuracy.Blocks.Stored
import Accuracy.Blocks.Exchange

/-! # Both prescribed orders at the port budget -/

open QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut

def bNames (q : ℕ) : Finset (Slots 1 q) := Finset.univ.map Function.Embedding.inr

abbrev aName (q : ℕ) : Slots 1 q := .inl 0

theorem bNames_iff {q : ℕ} {s : Slots 1 q} :
    s ∈ bNames q ↔ ∃ i, s = .inr i := by
  rw [bNames, Finset.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,Finset.mem_univ _,rfl⟩

theorem reverse_union (q : ℕ) : bNames q ∪ {aName q} = Finset.univ := by
  ext s
  rcases s with i|j
  · rw [Subsingleton.elim i 0]
    simp [aName]
  · simp [bNames_iff]

theorem both {T : Register} [Nonempty T] {ε : ℝ}
    (hd : 2 ≤ Fintype.card T) (hε : 0 < ε) :
    ∃ m : ℕ, m+1 ≤ Upper.budget (Fintype.card T) ε ∧
      (∃ c : SwitchCircuit T m 1, Prescribed label c ∧ c.Simulates ε) ∧
      (∃ c : SwitchCircuit T 1 m, Prescribed (other label) c ∧ c.Simulates ε) := by
  obtain ⟨m,R₀,H,U,V,read,hm,he⟩ := Port.q_program hd hε
  have ha (t : Slots m 1) (ht : t ∈ aNames m) : label t = true := by
    obtain ⟨i,rfl⟩ := aNames_iff.mp ht
    rfl
  have hb (t : Slots 1 m) (ht : t ∈ bNames m) : other label t = true := by
    obtain ⟨i,rfl⟩ := bNames_iff.mp ht
    rfl
  obtain ⟨c,hc,hc'⟩ := programmed (T := T) (H := H) (R₀ := R₀) (q := m) U V read he
    (by simp [aNames]) ha (s := bName m) rfl (names_union m)
  obtain ⟨d,hd,hd'⟩ := programmed (T := T) (H := H) (R₀ := R₀) (q := m) U V read he
    (by simp [bNames]) hb (s := aName m) rfl (reverse_union m)
  exact ⟨m,Nat.succ_le_succ hm,⟨c,hc,direct hc'⟩,
    exchange d,exchange_order hd,exchange_simulates hd'⟩

end QuantumSwitch.Accuracy.Blocks
