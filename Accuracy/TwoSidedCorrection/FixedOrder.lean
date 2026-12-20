import Accuracy.TwoSidedCorrection.Inventory

/-!
# Fixed-order certificates

The ambient circuit type allows arbitrary instruments. For this upper
bound we require a single prescribed list of query names and only
singleton instruments. Consequently no branch can change the schedule.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open QIT

noncomputable section

variable {S : Type} [DecidableEq S] {p : S → Ports}
  {X Y Z : Register} {Ω Δ : Finset S} {l r : List S}

def Follows {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω) (l : List S) : Prop :=
  match c with
  | .finish _ => l = []
  | .query s _ _ next => ∃ u, l = s :: u ∧ Follows next u
  | @Circuit.branch _ _ _ _ _ _ ι _ _ _ next => ∃ i : ι, ∀ j, j = i ∧ Follows (next j) l

namespace Follows

theorem pre {c : Circuit p Y Z Ω} (h : Follows c l) (D : Channel X Y) :
    Follows (c.pre (X := X) D) l := by
  rw [Circuit.pre, Follows]
  exact ⟨(),fun j => ⟨Subsingleton.elim j (),h⟩⟩

theorem post {c : Circuit p X Y Ω} (h : Follows c l) (D : Channel Y Z) :
    Follows (c.post (Z := Z) D) l := by
  induction c generalizing l with
  | finish _ => exact h
  | query s h' R next ih =>
    rw [Follows] at h
    obtain ⟨u,hu,hc⟩ := h
    rw [Circuit.post, Follows]
    exact ⟨u,hu,ih hc D⟩
  | branch M next ih =>
    rw [Follows] at h
    obtain ⟨i,hi⟩ := h
    rw [Circuit.post, Follows]
    exact ⟨i,fun j => ⟨(hi j).1,ih j (hi j).2 D⟩⟩

theorem cast {c : Circuit p X Y Ω} (h : Follows c l) (e : Ω = Δ) :
    Follows (c.castSlots e) l := by
  subst Δ
  exact h

theorem memory {c : Circuit p X Y Ω} (h : Follows c l) (R : Register) :
    Follows (c.withMemory R) l := by
  induction c generalizing l with
  | finish _ => exact h
  | query s h' K next ih =>
    rw [Follows] at h
    obtain ⟨u,hu,hc⟩ := h
    rw [Circuit.withMemory]
    apply Follows.pre
    rw [Follows]
    exact ⟨u,hu,(ih hc).pre _⟩
  | branch M next ih =>
    rw [Follows] at h
    obtain ⟨i,hi⟩ := h
    rw [Circuit.withMemory, Follows]
    exact ⟨i,fun j => ⟨(hi j).1,ih j (hi j).2⟩⟩

theorem onRight {c : Circuit p X Y Ω} (h : Follows c l) (R : Register) :
    Follows (c.onRight R) l := by
  rw [Circuit.onRight]
  apply Follows.post
  apply Follows.pre
  exact h.memory R

theorem seq {c : Circuit p X Y Ω} {d : Circuit p Y Z Δ} (h : Follows c l)
    (g : Follows d r) (hd : Disjoint Ω Δ) : Follows (c.seq d hd) (l ++ r) := by
  induction c generalizing l with
  | finish D =>
    rw [Follows] at h
    rw [h, List.nil_append, Circuit.seq]
    apply Follows.cast
    exact g.pre D
  | query s h' R next ih =>
    rw [Follows] at h
    obtain ⟨u,hu,hc⟩ := h
    rw [Circuit.seq]
    apply Follows.cast
    rw [Follows]
    exact ⟨u ++ r,by rw [hu,List.cons_append],ih hc g _⟩
  | branch M next ih =>
    rw [Follows] at h
    obtain ⟨i,hi⟩ := h
    rw [Circuit.seq, Follows]
    exact ⟨i,fun j => ⟨(hi j).1,ih j (hi j).2 g hd⟩⟩

end Follows

end

end QuantumSwitch.Accuracy.TwoSided
