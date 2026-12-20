import Accuracy.Cut.Cost
import QuantumSwitch.Circuits.Retention
import QuantumSwitch.Circuits.Named.Total
import QuantumSwitch.Channels.Wires

/-!
# Null histories and two-block schedules

A forbidden query is detected immediately before it is made. The mass
charged there is the trace of the current state. The rest of that history
is deterministic after summing its continuations, so this counts each
violating history only once. The starting label is either prescribed or
chosen when the first call is actually made.
-/

open QIT Matrix
open scoped ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut.Prune

open Circuit

variable {T X Y : Register} {S : Type} [DecidableEq S] {Ω : Finset S}

def order (a : S → Bool) (free : Bool) (c : Circuit (homPorts S T) X Y Ω) : Prop :=
  if free then Consecutive a c else Prescribed a c

def initial (a : S → Bool) (free : Bool) (s : S) : S → Bool :=
  if free && !(a s) then other a else a

theorem order_query (a : S → Bool) (free : Bool) (s : S) (hs : s ∉ Ω) (H : Register)
    (d : Circuit (homPorts S T) (T.tensor H) Y Ω) :
    order a free (.query s hs H d) ↔
      if initial a free s s then order (initial a free s) false d
      else num a Ω = 0 := by
  cases free <;> cases ha : a s <;>
    simp [order, Consecutive, prescribed_query, initial, other, ha]

theorem order_branch {ι : Type} [Fintype ι] {Z : ι → Register}
    (a : S → Bool) (free : Bool) (M : Instrument X Z)
    (d : ∀ i, Circuit (homPorts S T) (Z i) Y Ω) :
    order a free (.branch M d) ↔ ∀ i, order a free (d i) := by
  cases free <;> simp [order, Consecutive, Prescribed]

/-- Probability of ever violating the chosen rule. For an unnormalized
current state this is the absolute mass of the bad continuations. -/
def mass {X Y : Register} {Ω : Finset S} (c : Circuit (homPorts S T) X Y Ω)
    (a : S → Bool) (free : Bool) (A : Boxes (homPorts S T)) : CMatrix X → ℂ :=
  match c with
  | .finish _ => fun _ => 0
  | @Circuit.query _ _ _ _ Δ s _ H next => fun ρ =>
    if initial a free s s then
      mass next (initial a free s) false A (((A s).prod (Channel.idChannel H)).map ρ)
    else if num a Δ = 0 then 0 else ρ.trace
  | @Circuit.branch _ _ _ _ _ _ ι _ _ M next => fun ρ =>
    ∑ i : ι, mass (next i) a free A (M.op i ρ)

theorem mass_of_order (c : Circuit (homPorts S T) X Y Ω) (a : S → Bool) (free : Bool)
    (h : order a free c) (A : Boxes (homPorts S T)) (ρ : CMatrix X) :
    mass c a free A ρ = 0 := by
  induction c generalizing a free with
  | finish => rfl
  | query s hs H next ih =>
    rw [order_query] at h
    rw [mass]
    split
    · rename_i e
      rw [ite_eq_left e] at h
      exact ih _ false h _
    · rename_i e
      rw [ite_eq_right e] at h
      simp [h]
  | branch M next ih =>
    rw [order_branch] at h
    rw [mass]
    exact Finset.sum_eq_zero fun i _ => ih i a free (h i) _

/-- There is always a deterministic fallback with every remaining
name present and every first-label name before every second-label one. -/
theorem fallback [Nonempty T] [Nonempty Y] (a : S → Bool)
    (X : Register) (Ω : Finset S) :
    ∃ d : Circuit (homPorts S T) X Y Ω, Prescribed a d := by
  classical
  induction Ω using Finset.strongInductionOn generalizing X with
  | _ Ω ih =>
    rcases Ω.eq_empty_or_nonempty with h | h
    · subst Ω
      exact ⟨.finish (Channel.replacer (QIT.Classical.basisState (Classical.arbitrary Y))),trivial⟩
    have pick : ∃ s ∈ Ω, a s = true ∨ num a (Ω.erase s) = 0 := by
      by_cases e : ∃ t ∈ Ω, a t = true
      · obtain ⟨s,hs,ha⟩ := e
        exact ⟨s,hs,.inl ha⟩
      obtain ⟨s,hs⟩ := h
      refine ⟨s,hs,.inr (Finset.card_eq_zero.mpr ?_)⟩
      ext t
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
      exact fun ht => e ⟨t,ht.1.2,ht.2⟩
    obtain ⟨s,hs,ha⟩ := pick
    let H := Register.of Unit
    obtain ⟨d,hd⟩ := ih (Ω.erase s) (Finset.erase_ssubset hs) (T.tensor H)
    let D : Channel X (T × H) :=
      Channel.replacer (QIT.Classical.basisState (Classical.arbitrary (T × H)))
    let q := Circuit.query (p := homPorts S T) s (Finset.notMem_erase _ _) H d
    have hq : Prescribed a q := by
      unfold q
      rw [prescribed_query]
      split
      · exact hd
      · rename_i e
        exact ha.resolve_left e
    have hp : Prescribed a (q.pre (X := X) D) := fun _ => hq
    have hvalid : ∃ c : Circuit (homPorts S T) X Y (insert s (Ω.erase s)),
        Prescribed a c := ⟨_,hp⟩
    rw [Finset.insert_erase hs] at hvalid
    exact hvalid

end QuantumSwitch.Accuracy.Cut.Prune
