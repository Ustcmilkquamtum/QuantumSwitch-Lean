import Accuracy.Cut.NullBranches
import QuantumSwitch.Circuits.Named.Ready

/-!
# The physical event of violating a two-block order

Classify each completed history by a single bit. The two output maps are
CP, sum to the actual channel, and the trace in the violating class is
the prefix mass used in pruning. Vanishing of that mass on input states
also rules out a violating output on every reference.
-/

open QIT Matrix
open scoped ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut.Prune
open Circuit

variable {T X Y : Register} {S : Type} [DecidableEq S] {Ω : Finset S}

def event {X Y : Register} {Ω : Finset S} (c : Circuit (homPorts S T) X Y Ω)
    (a : S → Bool) (free : Bool) (A : Boxes (homPorts S T)) (bad : Bool) :
    MatrixMap X Y :=
  match c with
  | .finish D => if bad then 0 else D.map
  | @Circuit.query _ _ _ _ Δ s hs H next =>
    if initial a free s s then
      (event next (initial a free s) false A bad).comp (extend H (A s).map)
    else if num a Δ = 0 then
      if bad then 0 else (Circuit.query s hs H next).run (fun j => (A j).map)
    else if bad then (Circuit.query s hs H next).run (fun j => (A j).map) else 0
  | @Circuit.branch _ _ _ _ _ _ ι _ _ M next =>
    ∑ i : ι, (event (next i) a free A bad).comp (M.op i)

theorem event_sum (c : Circuit (homPorts S T) X Y Ω) (a : S → Bool) (free : Bool)
    (A : Boxes (homPorts S T)) :
    event c a free A true + event c a free A false = (c.channel A).map := by
  change _ = c.run (fun i => (A i).map)
  induction c generalizing a free with
  | finish => simp [event,run]
  | query s hs H next ih =>
    rw [event,event]
    split
    · rw [← LinearMap.add_comp,ih]
      rfl
    · split <;> simp
  | branch M next ih =>
    rw [event,event,run,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← LinearMap.add_comp,ih]

theorem event_cp (c : Circuit (homPorts S T) X Y Ω) (a : S → Bool) (free : Bool)
    (A : Boxes (homPorts S T)) (bad : Bool) :
    MatrixMap.IsCompletelyPositive (event c a free A bad) := by
  induction c generalizing a free with
  | @finish X Y D =>
    rw [event]
    split
    · exact Named.cp_zero X Y
    · exact D.completelyPositive
  | @query Y Δ s hs H next ih =>
    rw [event]
    split
    · exact MatrixMap.isCompletelyPositive_comp _ _ (ih _ false)
        (((A s).prod (Channel.idChannel H)).completelyPositive)
    · have hc := ((Circuit.query s hs H next).channel A).completelyPositive
      split_ifs <;> first | exact hc | exact Named.cp_zero (T.tensor H) Y
  | branch M next ih =>
    rw [event]
    exact Circuit.cp_sum _ fun i =>
      MatrixMap.isCompletelyPositive_comp _ _ (ih i a free) (M.cp i)

theorem event_trace (c : Circuit (homPorts S T) X Y Ω) (a : S → Bool) (free : Bool)
    (A : Boxes (homPorts S T)) (ρ : CMatrix X) :
    (event c a free A true ρ).trace = mass c a free A ρ := by
  induction c generalizing a free with
  | finish => simp [mass,event]
  | query s hs H next ih =>
    rw [event,mass]
    split
    · rw [LinearMap.comp_apply,ih]
      rfl
    · split
      · simp
      · exact ((Circuit.query s hs H next).channel A).tracePreserving ρ
  | branch M next ih =>
    rw [event,mass,LinearMap.sum_apply,Matrix.trace_sum]
    exact Finset.sum_congr rfl fun i _ => ih i a free _

theorem zero_event_reference (c : Circuit (homPorts S T) X Y Ω) (a : S → Bool)
    (free : Bool) (A : Boxes (homPorts S T))
    (h : ∀ ρ : State X, mass c a free A ρ.matrix = 0)
    (R : Register) :
    extend R (event c a free A true) = 0 := by
  have he : event c a free A true = 0 := by
    apply ext_states (X := X) (Y := Y)
    intro ρ
    have hp := MatrixMap.isCompletelyPositive_mapsPositive _
      (event_cp c a free A true) _ ρ.pos
    exact hp.trace_eq_zero_iff.mp ((event_trace _ _ _ _ _).trans (h ρ))
  rw [he]
  apply LinearMap.ext
  intro ρ
  ext i j
  rw [extend_apply]
  rfl

end QuantumSwitch.Accuracy.Cut.Prune
