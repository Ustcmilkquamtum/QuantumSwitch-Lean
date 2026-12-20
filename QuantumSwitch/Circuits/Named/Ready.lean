import QuantumSwitch.Circuits.Named.Syntax

/-!
# Embedding deterministic choices in next-slot instruments

A name of zero probability is represented with a zero CP map and a
zero-dimensional memory. The instrument, including those branches, is
trace preserving at every node.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Named

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y : Register} {Ω : Finset S}

theorem cp_zero (X Y : Register) :
    MatrixMap.IsCompletelyPositive (0 : MatrixMap X Y) := by
  have h : (0 : MatrixMap X Y) = MatrixMap.ofKraus (fun _ : Empty => 0) := by
    apply LinearMap.ext
    intro ρ
    simp [MatrixMap.ofKraus]
  rw [h]
  exact MatrixMap.ofKraus_completelyPositive _

def emptyChannel (X Y : Register) [IsEmpty X] : Channel X Y where
  map := 0
  completelyPositive := cp_zero X Y
  tracePreserving := by intro ρ; simp [Matrix.trace]
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _ (cp_zero X Y)

abbrev emptyMemory := Register.of Empty

theorem dead (p : S → Ports) (X Y : Register) [IsEmpty X] (Ω : Finset S) :
    Nonempty (Named p X Y Ω) := by
  induction Ω using Finset.strongInductionOn generalizing X with
  | _ Ω ih =>
    rcases Ω.eq_empty_or_nonempty with h | h
    · subst Ω
      exact ⟨finish (emptyChannel X Y)⟩
    let M : Instrument X (fun s : Ω => (p s).input.tensor emptyMemory) :=
      { op := fun _ => 0
        cp := fun s => cp_zero _ _
        total := by intro ρ; simp [Matrix.trace] }
    exact ⟨pick h (fun _ => emptyMemory) M fun s => Classical.choice
      (ih (Ω.erase s) (Finset.erase_ssubset s.property) ((p s).output.tensor emptyMemory))⟩

theorem sum_selected {B : Type} [AddCommMonoid B] {s : S} (hs : s ∈ Ω)
    (v : B) : (∑ t : Ω, if t.val = s then v else 0) = v := by
  rw [Finset.sum_eq_single (⟨s,hs⟩ : Ω)]
  · simp
  · exact fun t _ ht => ite_eq_right (fun e => ht (Subtype.ext e))
  · simp

/-- Start from a state already presented to a prescribed next slot. -/
theorem ready (s : S) (hs : s ∉ Ω) (R : Register)
    (c : Named p ((p s).output.tensor R) Y Ω) :
    ∃ d : Named p ((p s).input.tensor R) Y (insert s Ω), ∀ A : Circuit.Test p,
      d.test A = (c.test (A.after s)).comp (Circuit.extend R (A [] s)) := by
  let X := (p s).input.tensor R
  let Δ := insert s Ω
  have h : s ∈ Δ := Finset.mem_insert_self _ _
  have aux (t : S) :
      ∃ H : Register, ∃ L : MatrixMap X ((p t).input × H),
        ∃ next : Named p ((p t).output.tensor H) Y (Δ.erase t),
          MatrixMap.IsCompletelyPositive L ∧
          (∀ ρ, (L ρ).trace = if t = s then ρ.trace else 0) ∧
          ∀ A : Circuit.Test p, (next.test (A.after t)).comp
            ((Circuit.extend H (A [] t)).comp L) =
            if t = s then (c.test (A.after s)).comp (Circuit.extend R (A [] s)) else 0 := by
    by_cases e : t = s
    · subst t
      have he : Δ.erase s = Ω := Finset.erase_insert hs
      rw [he]
      refine ⟨R, (Channel.idChannel X).map, c, (Channel.idChannel X).completelyPositive, ?_, ?_⟩
      · intro ρ
        rw [ite_eq_left rfl]
        exact (Channel.idChannel X).tracePreserving ρ
      · intro A
        rw [ite_eq_left rfl, Circuit.right_id]
    · obtain ⟨d⟩ := dead p ((p t).output.tensor emptyMemory) Y (Δ.erase t)
      exact ⟨emptyMemory, 0, d, cp_zero X ((p t).input.tensor emptyMemory), by simp [e], by simp [e]⟩
  choose H L next hcp htr ht using fun t : Δ => aux t
  let M : Instrument X (fun t : Δ => (p t).input.tensor (H t)) :=
    { op := L
      cp := hcp
      total := by
        intro ρ
        exact (Finset.sum_congr rfl fun t _ => htr t ρ).trans (sum_selected h ρ.trace) }
  refine ⟨pick ⟨s,h⟩ H M next, fun A => ?_⟩
  exact (Finset.sum_congr rfl fun t _ => ht t A).trans (sum_selected h _)

end QuantumSwitch.Named
