import Accuracy.Cut.Prefix

/-!
# Consecutive labels and the event of starting with a given label

The predicates refer to the syntax of the adaptive circuit on every
classical history. The instrument choosing an order need not be independent
of the input.
-/

open Matrix QIT
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Circuit

variable {T X Y : Register} {S : Type} [DecidableEq S]
  {Ω : Finset S} (a : S → Bool)

def other : S → Bool := fun s => !(a s)

omit [DecidableEq S] in
@[simp] theorem other_other : other (other a) = a := by funext s; simp [other]

def num (Ω : Finset S) := (Ω.filter fun s => a s).card

omit [DecidableEq S] in
@[simp] theorem num_empty : num a ∅ = 0 := by simp [num]

theorem num_insert {s : S} (hs : s ∉ Ω) :
    num a (insert s Ω) = if a s then num a Ω + 1 else num a Ω := by
  simp only [num, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    simp [hs]
  · rfl

omit [DecidableEq S] in
theorem num_zero (h : num a Ω = 0) {s : S} (hs : s ∈ Ω) : a s = false := by
  have ht := Finset.card_eq_zero.mp h
  by_contra! ha
  have he : s ∈ Ω.filter (fun s => a s) := Finset.mem_filter.mpr ⟨hs, by simpa using ha⟩
  simp [ht] at he

/-- All first-label calls precede all second-label calls. -/
def Prescribed {X Y : Register} {Ω : Finset S}
    (c : Circuit (homPorts S T) X Y Ω) : Prop :=
  match c with
  | finish _ => True
  | @query _ _ _ _ Ω s _ _ d => if a s then Prescribed d else num a Ω = 0
  | branch _ d => ∀ i, Prescribed (d i)

/-- Either order may be chosen by the initial instrument. -/
def Consecutive {X Y : Register} {Ω : Finset S}
    (c : Circuit (homPorts S T) X Y Ω) : Prop :=
  match c with
  | finish _ => True
  | query s _ _ d => if a s then Prescribed a d else Prescribed (other a) d
  | branch _ d => ∀ i, Consecutive (d i)

theorem consecutive_other (c : Circuit (homPorts S T) X Y Ω) :
    Consecutive (other a) c ↔ Consecutive a c := by
  induction c with
  | finish => simp [Consecutive]
  | query s _ _ _ _ =>
    rw [Consecutive, Consecutive, other_other]
    cases h : a s <;> simp [other,h]
  | branch _ _ ih => simp only [Consecutive, ih]

def fill (A B : Channel T T) : Filling (homPorts S T) :=
  fun s => if a s then A.map else B.map

omit [DecidableEq S] in
theorem fill_tp (A B : Channel T T) (s : S) :
    MatrixMap.IsTracePreserving (fill a A B s) := by
  unfold fill
  split
  · exact A.tracePreserving
  · exact B.tracePreserving

def starts {X Y : Register} {Ω : Finset S}
    (c : Circuit (homPorts S T) X Y Ω) (A B : Channel T T) : MatrixMap X Y :=
  match c with
  | finish _ => 0
  | query s h R d => if a s then (query s h R d).run (fill a A B) else 0
  | branch M d => ∑ i, (starts (d i) A B).comp (M.op i)

omit [DecidableEq S] in
theorem fill_other (A B : Channel T T) : fill (other a) B A = fill a A B := by
  funext s
  cases hs : a s <;> simp [fill, other, hs]

theorem starts_sum (c : Circuit (homPorts S T) X Y Ω) (h : Ω.Nonempty) (A B : Channel T T) :
    starts a c A B + starts (other a) c B A = c.run (fill a A B) := by
  induction c with
  | finish => simp at h
  | query s _ _ _ _ =>
    rw [starts, starts, fill_other]
    cases hs : a s <;> simp [other,hs]
  | branch M d ih =>
    rw [starts, starts, run, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← LinearMap.add_comp, ih i h]

theorem starts_trace (c : Circuit (homPorts S T) X Y Ω)
    (A B A' B' : Channel T T) (ρ : CMatrix X) :
    (starts a c A B ρ).trace = (starts a c A' B' ρ).trace := by
  induction c with
  | finish => rfl
  | query s h R d _ =>
    rw [starts, starts]
    split
    · rw [run_tp _ _ (fill_tp a A B), run_tp _ _ (fill_tp a A' B')]
    · rfl
  | branch M d ih =>
    rw [starts, starts, LinearMap.sum_apply, LinearMap.sum_apply, Matrix.trace_sum,
      Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => ih i _

end QuantumSwitch.Accuracy.Cut
