import QuantumSwitch.Circuits.Named.Normalize

/-!
# Nonzero private memory dimensions

For physical ports with nonempty input spaces and a nonempty final
output, the zero-dimensional memories used for impossible outcomes can
all be replaced by ordinary inhabited registers. The test equality still
holds for all linear fillings, including those that are not positive.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Named

variable {S : Type} [DecidableEq S] {p : S → Ports} {Ω : Finset S}
variable {X Y : Register}

def Positive {X Y : Register} {Ω : Finset S} (c : Named p X Y Ω) : Prop :=
  match c with
  | finish _ => True
  | pick _ R _ next => ∀ s, Nonempty (R s) ∧ (next s).Positive

private def prepare (X Y : Register) [Nonempty Y] : Channel X Y :=
  Channel.replacer (QIT.Classical.basisState (Classical.arbitrary Y))

theorem standby [Nonempty Y] (hp : ∀ s, Nonempty (p s).input) (X : Register)
    (Ω : Finset S) : ∃ d : Named p X Y Ω, d.Positive := by
  classical
  induction Ω using Finset.strongInductionOn generalizing X with
  | _ Ω ih =>
    rcases Ω.eq_empty_or_nonempty with h | h
    · subst Ω
      exact ⟨.finish (prepare X Y), trivial⟩
    obtain ⟨t,ht⟩ := h
    let H := Register.of Unit
    let D (s : Ω) : Channel X ((p s).input × H) :=
      letI := hp s
      prepare X ((p s).input.tensor H)
    have hcp (s : Ω) : MatrixMap.IsCompletelyPositive
        (if s.val = t then (D s).map else 0) := by
      split
      · exact (D s).completelyPositive
      · exact cp_zero X ((p s).input.tensor H)
    let M : Instrument X (fun s : Ω => (p s).input.tensor H) :=
      { op := fun s => if s.val = t then (D s).map else 0
        cp := hcp
        total := by
          intro ρ
          refine Eq.trans ?_ (sum_selected ht ρ.trace)
          refine Finset.sum_congr rfl fun s _ => ?_
          split
          · exact (D s).tracePreserving ρ
          · simp }
    choose d hd using fun s : Ω =>
      ih (Ω.erase s) (Finset.erase_ssubset s.property) ((p s).output.tensor H)
    exact ⟨pick ⟨t,ht⟩ (fun _ => H) M d, fun s => ⟨⟨()⟩,hd s⟩⟩

theorem positive (hp : ∀ s, Nonempty (p s).input)
    (c : Named p X Y Ω) (hy : Nonempty Y) :
    ∃ d : Named p X Y Ω, d.Positive ∧ ∀ A, d.test A = c.test A := by
  classical
  revert hy
  induction c with
  | finish D => exact fun _ => ⟨.finish D, trivial, fun _ => rfl⟩
  | @pick X Y Ω h R M next ih =>
    intro hy
    let _ : Nonempty Y := hy
    have aux (s : Ω) :
        ∃ H : Register, ∃ L : MatrixMap X ((p s).input × H),
          ∃ d : Named p ((p s).output.tensor H) Y (Ω.erase s),
            Nonempty H ∧ MatrixMap.IsCompletelyPositive L ∧ d.Positive ∧
            (∀ ρ, (L ρ).trace = (M.op s ρ).trace) ∧
            ∀ A : Circuit.Test p, (d.test (A.after s)).comp
              ((Circuit.extend H (A [] s)).comp L) =
              ((next s).test (A.after s)).comp
                ((Circuit.extend (R s) (A [] s)).comp (M.op s)) := by
      by_cases e : Nonempty (R s)
      · obtain ⟨d,hd,he⟩ := ih s hy
        exact ⟨R s,M.op s,d,e,M.cp s,hd,fun _ => rfl,fun A => by rw [he]⟩
      let H := Register.of Unit
      obtain ⟨d,hd⟩ := standby (Y := Y) hp ((p s).output.tensor H) (Ω.erase s)
      have : IsEmpty (R s) := not_nonempty_iff.mp e
      have hz : M.op s = 0 := by
        apply LinearMap.ext
        intro ρ
        ext a
        exact isEmptyElim a.2
      exact ⟨H,0,d,⟨()⟩,cp_zero X ((p s).input.tensor H),hd,by simp [hz],by simp [hz]⟩
    choose H L d hn hc hd htr he using aux
    let N : Instrument X (fun s : Ω => (p s).input.tensor (H s)) :=
      { op := L
        cp := hc
        total := fun ρ => (Finset.sum_congr rfl fun s _ => htr s ρ).trans (M.total ρ) }
    refine ⟨pick h H N d, fun s => ⟨hn s,hd s⟩, fun A => ?_⟩
    exact Finset.sum_congr rfl fun s _ => he s A

theorem positive_circuit [Nonempty Y] (hp : ∀ s, Nonempty (p s).input)
    (c : Circuit p X Y Ω) :
    ∃ d : Named p X Y Ω, d.Positive ∧ ∀ A, d.test A = c.test A := by
  obtain ⟨b,hb⟩ := c.normalize
  obtain ⟨d,hd,he⟩ := positive hp b inferInstance
  exact ⟨d,hd,fun A => (he A).trans (hb A)⟩

end QuantumSwitch.Named
