import Accuracy.Lower.Encoded.TwoBanks
import QuantumSwitch.QueryComplexity.Switch

/-! # Exact query inventory for the program and live stages -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

abbrev Names (n : ℕ) := Slots (n+1) (n+1)

def firstCall (n : ℕ) : Names n := .inl 0
def secondCall (n : ℕ) : Names n := .inr 0

def aSlot (n : ℕ) : Fin n ↪ Names n :=
  ⟨fun i => .inl i.succ, fun _ _ h => Fin.succ_injective _ (Sum.inl.inj h)⟩

def bSlot (n : ℕ) : Fin n ↪ Names n :=
  ⟨fun i => .inr i.succ, fun _ _ h => Fin.succ_injective _ (Sum.inr.inj h)⟩

def bankA (n : ℕ) := Finset.univ.map (aSlot n)
def bankB (n : ℕ) := Finset.univ.map (bSlot n)
def liveSlots (n : ℕ) : Finset (Names n) := {firstCall n,secondCall n}

theorem card_bankA (n : ℕ) : (bankA n).card = n := by simp [bankA]

theorem card_bankB (n : ℕ) : (bankB n).card = n := by simp [bankB]

theorem bankA_disjoint (n : ℕ) : Disjoint (bankA n) (bankB n ∪ liveSlots n) := by
  rw [Finset.disjoint_left]
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  simp [aSlot,bankB,bSlot,liveSlots,firstCall,secondCall]
  exact fun h => Fin.succ_ne_zero j (Sum.inl.inj h)

theorem bankB_disjoint (n : ℕ) : Disjoint (bankB n) (liveSlots n) := by
  rw [Finset.disjoint_left]
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  simp [bSlot,liveSlots,firstCall,secondCall]
  exact fun h => Fin.succ_ne_zero j (Sum.inr.inj h)

theorem inventory (n : ℕ) : bankA n ∪ (bankB n ∪ liveSlots n) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  rintro (i|i)
  · cases i using Fin.cases with
    | zero => simp [liveSlots,firstCall]
    | succ i => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · cases i using Fin.cases with
    | zero => simp [liveSlots,secondCall]
    | succ i =>
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
