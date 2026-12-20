import QuantumSwitch.QueryComplexity.Switch
import QuantumSwitch.Circuits.Batch

/-!
# Named query inventories in the order B, A, B

The two B intervals are disjoint subsets of the same B inventory. All
names are used once, independently of the control and of the channels.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Inventory

open QIT Finset

noncomputable section

def early (m p q : ℕ) : Finset (Slots m (p+q)) :=
  univ.map ⟨fun i : Fin p => Sum.inr (Fin.castAdd q i), by
    intro a b h
    have he := congrArg Fin.val (Sum.inr.inj h)
    exact Fin.ext he⟩

def middle (m p q : ℕ) : Finset (Slots m (p+q)) :=
  univ.map ⟨fun i : Fin m => Sum.inl i, Sum.inl_injective⟩

def late (m p q : ℕ) : Finset (Slots m (p+q)) :=
  univ.map ⟨fun i : Fin q => Sum.inr (Fin.natAdd p i), by
    intro a b h
    apply Fin.ext
    simpa using congrArg Fin.val (Sum.inr.inj h)⟩

variable (m p q : ℕ)

@[simp] theorem early_card : (early m p q).card = p := by simp [early]
@[simp] theorem middle_card : (middle m p q).card = m := by simp [middle]
@[simp] theorem late_card : (late m p q).card = q := by simp [late]

theorem first_disjoint : Disjoint (early m p q) (middle m p q) := by
  apply disjoint_left.mpr
  intro x he hm
  obtain ⟨i,_,rfl⟩ := mem_map.mp he
  obtain ⟨j,_,h⟩ := mem_map.mp hm
  contradiction

theorem last_disjoint : Disjoint (early m p q ∪ middle m p q) (late m p q) := by
  apply disjoint_left.mpr
  intro x h hl
  obtain ⟨j,_,rfl⟩ := mem_map.mp hl
  rcases mem_union.mp h with he | hm
  · obtain ⟨i,_,hij⟩ := mem_map.mp he
    have h : i.val = p + j.val := congrArg Fin.val (Sum.inr.inj hij)
    omega
  obtain ⟨i,_,h⟩ := mem_map.mp hm
  contradiction

theorem covers : early m p q ∪ middle m p q ∪ late m p q = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_union_of_disjoint (last_disjoint m p q), card_union_of_disjoint (first_disjoint m p q),
    early_card, middle_card, late_card]
  simp [Slots]
  omega

variable {m p q} {T X Y : Register}

def fill (T : Register) (m r : ℕ) (A B : Channel T T) :
    Circuit.Filling (Circuit.homPorts (Slots m r) T) :=
  fun s => (Sum.elim (fun _ => A) (fun _ => B) s).map

theorem run_early (c : Circuit (Circuit.homPorts (Slots m (p+q)) T) X Y (early m p q))
    (A B : Channel T T) : c.run (fill T m (p+q) A B) = c.run (fun _ => B.map) := by
  apply Circuit.run_congr
  intro i h
  obtain ⟨_,_,rfl⟩ := mem_map.mp h
  rfl

theorem run_middle (c : Circuit (Circuit.homPorts (Slots m (p+q)) T) X Y (middle m p q))
    (A B : Channel T T) : c.run (fill T m (p+q) A B) = c.run (fun _ => A.map) := by
  apply Circuit.run_congr
  intro i h
  obtain ⟨_,_,rfl⟩ := mem_map.mp h
  rfl

theorem run_late (c : Circuit (Circuit.homPorts (Slots m (p+q)) T) X Y (late m p q))
    (A B : Channel T T) : c.run (fill T m (p+q) A B) = c.run (fun _ => B.map) := by
  apply Circuit.run_congr
  intro i h
  obtain ⟨_,_,rfl⟩ := mem_map.mp h
  rfl

end

end QuantumSwitch.Accuracy.TwoSided.Inventory
