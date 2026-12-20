import QuantumSwitch.Circuits.Provider
import QuantumSwitch.Channels.Wires

/-! # Provider whose ordinary queries precede the first handoff -/

open QIT
noncomputable section
namespace QuantumSwitch.Provider

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y T W H R P : Register} {Ω : Finset S}

/-- Run c, then split off the first output while retaining H. -/
def early {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω) (D : Channel Y (W × H))
    (F : Channel (T × H) W) : Provider p T W X Ω :=
  match c with
  | Circuit.finish E => handoff H (D.comp E) (.finish F)
  | Circuit.query s hs K next => query s hs K (early next D F)
  | Circuit.branch L next => Provider.branch L (fun i => early (next i) D F)

def finalStage (D : Channel Y (W × H)) (F : Channel (T × H) W)
    (M : Channel (W × R) (T × P)) : Channel (Y × R) (W × P) :=
  (F.prod (Channel.idChannel P)).comp
    ((Program.between H M).comp (D.prod (Channel.idChannel R)))

theorem early_run (c : Circuit p X Y Ω) (D : Channel Y (W × H)) (F : Channel (T × H) W)
    (M : Channel (W × R) (T × P)) (A : Circuit.Filling p) (h : Disjoint Ω ∅) :
    ((early (T := T) (W := W) (H := H) c D F).interact (R := R) (P := P) (.finish M) h).run A =
      (finalStage (T := T) (W := W) (H := H) (Y := Y) (R := R) (P := P) D F M).map.comp
        (Circuit.extend R (c.run A)) := by
  induction c with
  | finish E =>
    rw [early, interact, Circuit.run_pre, Circuit.run_castSlots, Circuit.run_seq,
      run_between, Circuit.run_withMemory, Circuit.run]
    change LinearMap.comp _ (Circuit.extend R (D.map.comp E.map)) = _
    rw [Circuit.extend_comp]
    rfl
  | query s hs K next ih =>
    rw [early, interact, Circuit.run_castSlots, Circuit.run_pre, Circuit.run, Circuit.run_pre,
      ih, Circuit.run, Circuit.extend_comp, Circuit.extend_twice]
    rfl
  | branch L next ih =>
    rw [early, interact, Circuit.run, Circuit.run, Circuit.extend_sum]
    apply LinearMap.ext
    intro ρ
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih, Circuit.extend_comp]
    rfl

/-- Formula for the visible joint channel. No restriction on the tester. -/
theorem early_joint (c : Circuit p X Y Ω) (D : Channel Y (W × H)) (F : Channel (T × H) W)
    (M : Channel (W × R) (T × P)) (A : Circuit.Boxes p) :
    (early (T := T) (W := W) (H := H) c D F).joint A R P M =
      (F.prod (Channel.idChannel P)).comp ((Program.between H M).comp
        ((D.comp (c.channel A)).prod (Channel.idChannel R))) := by
  apply Wires.channel_eq_of_map_eq
  let L := finalStage (T := T) (W := W) (H := H) (Y := Y) (R := R) (P := P) D F M
  refine Eq.trans (early_run (T := T) (W := W) (H := H) (R := R) (P := P) c D F M
    (fun s => (A s).map) (by simp)) ?_
  change L.map.comp (Circuit.extend R (c.channel A).map) =
    (F.prod (Channel.idChannel P)).map.comp ((Program.between H M).map.comp
      (Circuit.extend R (D.map.comp (c.channel A).map)))
  rw [Circuit.extend_comp]
  rfl

end QuantumSwitch.Provider
