import Accuracy.Cut.Dimension
import Accuracy.Upper.Ports

/-! # Certificates for the order of calls in circuit syntax -/

open QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Circuit

variable {T X Y Z : Register} {S : Type} [DecidableEq S] {a : S → Bool} {Ω Δ : Finset S}

theorem ordered_cast {c : Circuit (homPorts S T) X Y Ω} (h : Prescribed a c) (e : Ω = Δ) :
    Prescribed a (c.castSlots e) := by subst Δ; exact h

theorem ordered_pre {c : Circuit (homPorts S T) X Y Ω} (h : Prescribed a c) (L : Channel Z X) :
    Prescribed a (c.pre (X := Z) L) := fun _ => h

theorem ordered_post {c : Circuit (homPorts S T) X Y Ω} (h : Prescribed a c) (L : Channel Y Z) :
    Prescribed a (c.post (Z := Z) L) := by
  induction c with
  | finish _ => trivial
  | query s _ _ _ ih =>
    rw [Prescribed] at h
    rw [post,Prescribed]
    split at h <;> simp_all
  | branch _ _ ih => exact fun i => ih i (h i) L

theorem first_only (c : Circuit (homPorts S T) X Y Ω) (h : ∀ s ∈ Ω, a s = true) :
    Prescribed a c := by
  induction c with
  | finish _ => trivial
  | query s _ _ _ ih =>
    rw [Prescribed,ite_eq_left (h s (Finset.mem_insert_self _ _))]
    exact ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
  | branch _ _ ih => exact fun i => ih i h

theorem second_only (c : Circuit (homPorts S T) X Y Ω) (h : ∀ s ∈ Ω, a s = false) :
    Prescribed a c := by
  induction c with
  | finish _ => trivial
  | query s _ _ _ _ =>
    rw [Prescribed,h s (Finset.mem_insert_self _ _),ite_eq_right (by decide : false ≠ true),
      num,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun t ht => by simp [h t (Finset.mem_insert_of_mem ht)]
  | branch _ _ ih => exact fun i => ih i h

theorem ordered_seq (c : Circuit (homPorts S T) X Y Ω) (d : Circuit (homPorts S T) Y Z Δ)
    (hd : Disjoint Ω Δ) (h : ∀ s ∈ Ω, a s = true) (h' : ∀ s ∈ Δ, a s = false) :
    Prescribed a (c.seq d hd) := by
  induction c with
  | finish L => rw [seq]; exact ordered_cast (ordered_pre (second_only d h') L) _
  | query s _ _ _ ih =>
    rw [seq]
    apply ordered_cast
    rw [Prescribed,ite_eq_left (h s (Finset.mem_insert_self _ _))]
    exact ih d _ (fun t ht => h t (Finset.mem_insert_of_mem ht))
  | branch _ _ ih => exact fun i => ih i d hd h

theorem consecutive {c : Circuit (homPorts S T) X Y Ω} (h : Prescribed a c) :
    Consecutive a c := by
  induction c with
  | finish _ => trivial
  | query s _ _ d _ =>
    rw [Prescribed] at h
    rw [Consecutive]
    split at h
    · rename_i hs
      rwa [ite_eq_left hs]
    · rename_i hs
      rw [ite_eq_right hs]
      exact first_only d (fun _ ht => by simp [other,num_zero a h ht])
  | branch _ _ ih => exact fun i => ih i (h i)

end QuantumSwitch.Accuracy.Blocks
