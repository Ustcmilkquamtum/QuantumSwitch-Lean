import QuantumSwitch.Circuits.Named.Records
import QuantumSwitch.Circuits.Named.Syntax

/-!
# Absorbing arbitrary private instruments into the next-slot instrument

The same normalization works for all tests at once. This is important for
simulation since the normalized controller cannot know the supplied boxes.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Named

variable {ι θ S : Type} [Fintype ι] [DecidableEq ι] [Fintype θ]
variable [DecidableEq S] {p : S → Ports} {X Y : Register} {Ω : Finset S} {Z : ι → Register}

def collapse (B : θ → Register) (N : Instrument X Z) (R : ι → θ → Register)
    (M : ∀ i, Instrument (Z i) (fun s => (B s).tensor (R i s))) :
    Instrument X (fun s => (B s).tensor (store fun i => R i s)) where
  op := fun s => ∑ i, (write (B s) (fun j => R j s) i).comp ((M i).op s |>.comp (N.op i))
  cp := fun s => Circuit.cp_sum _ fun i =>
    MatrixMap.isCompletelyPositive_comp _ _ (write_cp _ _ i)
      (MatrixMap.isCompletelyPositive_comp _ _ ((M i).cp s) (N.cp i))
  total := by
    intro ρ
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Matrix.trace_sum]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (N.total ρ)
    refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ ((M i).total (N.op i ρ))
    exact Finset.sum_congr rfl fun s _ => write_tp (B s) (fun j => R j s) i _

theorem read_collapse (B : θ → Register) (N : Instrument X Z) (R : ι → θ → Register)
    (M : ∀ i, Instrument (Z i) (fun s => (B s).tensor (R i s)))
    (s : θ) (i : ι) (ρ : CMatrix X) :
    read (B s) (fun j => R j s) i ((collapse B N R M).op s ρ) =
      (M i).op s (N.op i ρ) := by
  simp only [collapse, LinearMap.sum_apply, LinearMap.comp_apply]
  exact read_sum (B s) (fun j => R j s) i (fun j => (M j).op s (N.op j ρ))

def conclude (N : Instrument X Z) (D : ∀ i, Channel (Z i) Y) : Channel X Y where
  map := ∑ i, (D i).map.comp (N.op i)
  completelyPositive := Circuit.cp_sum _ fun i =>
    MatrixMap.isCompletelyPositive_comp _ _ (D i).completelyPositive (N.cp i)
  tracePreserving := by
    intro ρ
    rw [LinearMap.sum_apply, Matrix.trace_sum]
    exact (Finset.sum_congr rfl fun i _ =>
      (D i).tracePreserving (N.op i ρ)).trans (N.total ρ)
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (Circuit.cp_sum _ fun i =>
      MatrixMap.isCompletelyPositive_comp _ _ (D i).completelyPositive (N.cp i))

/-- Collapse an arbitrary private outcome before a normalized tree.
The new tree has one element per next name, including zero-probability
outcomes. -/
theorem fuse (N : Instrument X Z) (c : ∀ i, Named p (Z i) Y Ω) :
    ∃ d : Named p X Y Ω, ∀ A : Circuit.Test p,
      d.test A = ∑ i, ((c i).test A).comp (N.op i) := by
  classical
  induction Ω using Finset.strongInductionOn generalizing X Z with
  | _ Ω ih =>
    rcases Ω.eq_empty_or_nonempty with h | h
    · subst Ω
      choose D he using fun i => (c i).exists_finish
      refine ⟨finish (conclude (Y := Y) N D), fun A => ?_⟩
      simp only [he, test]
      rfl
    choose R M next he using fun i => (c i).exists_pick h
    let H : Ω → Register := fun s => store (fun i => R i s)
    let L := collapse (fun s : Ω => (p s).input) N R M
    choose d hd using fun s : Ω =>
      ih (Ω.erase s) (Finset.erase_ssubset s.property)
        (retrieve (p s).output fun i => R i s) (fun i => next i s)
    refine ⟨pick h H L d, fun A => ?_⟩
    apply LinearMap.ext
    intro ρ
    simp only [he, test, LinearMap.sum_apply, LinearMap.comp_apply, hd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    change (next i s).test (A.after s)
        (read (p s).output (fun j => R j s) i (Circuit.extend (H s) (A [] s) (L.op s ρ))) = _
    rw [read_extend (p s).input, read_collapse (fun s : Ω => (p s).input) N R M s i ρ]

end QuantumSwitch.Named
