import Accuracy.Allocation.Physical.Value

/-! # Finite classical alternatives with different record spaces -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped Kronecker

universe u v

structure Ensemble (α : Type u) where
  J : Register
  get : J → α

namespace Ensemble

variable {α : Type u} {β : Type v} {V : Type} [AddCommMonoid V]

def total (G : Ensemble α) (f : α → V) := ∑ j, f (G.get j)

def Each (G : Ensemble α) (P : α → Prop) : Prop := ∀ j : G.J, P (G.get j)

def single (a : α) : Ensemble α := ⟨Register.of Unit, fun _ => a⟩

def both (G H : Ensemble α) : Ensemble α :=
  ⟨Register.of (G.J ⊕ H.J), Sum.elim G.get H.get⟩

def map (G : Ensemble α) (f : α → β) : Ensemble β := ⟨G.J, fun j => f (G.get j)⟩

def bundle {A : Type} [Fintype A] [DecidableEq A] (f : A → Ensemble α) : Ensemble α :=
  ⟨Register.of (Σ i, (f i).J), fun j => (f j.1).get j.2⟩

theorem total_single (a : α) (f : α → V) : (single a).total f = f a := by
  change (∑ _ : Unit, f a) = f a
  simp

theorem total_both (G H : Ensemble α) (f : α → V) :
    (both G H).total f = G.total f + H.total f := by
  exact Fintype.sum_sum_type (fun x => f (Sum.elim G.get H.get x))

theorem total_map (G : Ensemble α) (g : α → β) (f : β → V) :
    (G.map g).total f = G.total fun a => f (g a) := rfl

theorem total_bundle {A : Type} [Fintype A] [DecidableEq A] (G : A → Ensemble α)
    (f : α → V) : (bundle G).total f = ∑ i, (G i).total f := by
  exact Fintype.sum_sigma (fun x : Σ i, (G i).J => f ((G x.1).get x.2))

theorem total_congr {G : Ensemble α} {f g : α → V} (h : G.Each fun a => f a = g a) :
    G.total f = G.total g :=
  Finset.sum_congr rfl fun j _ => h j

theorem each_single (a : α) (P : α → Prop) : (single a).Each P ↔ P a :=
  ⟨fun h => h (),fun h _ => h⟩

theorem each_both (G H : Ensemble α) (P : α → Prop) :
    (both G H).Each P ↔ G.Each P ∧ H.Each P := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  · rintro ⟨h,g⟩ (i|i)
    · exact h i
    · exact g i

theorem each_map (G : Ensemble α) (g : α → β) (P : β → Prop) :
    (G.map g).Each P ↔ G.Each fun a => P (g a) := Iff.rfl

theorem each_bundle {A : Type} [Fintype A] [DecidableEq A] (G : A → Ensemble α)
    (P : α → Prop) : (bundle G).Each P ↔ ∀ i, (G i).Each P := by
  exact ⟨fun h i j => h ⟨i,j⟩,fun h j => h j.1 j.2⟩

end Ensemble

end QuantumSwitch.Accuracy.Allocation.Physical
