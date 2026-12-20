import QuantumSwitch.Channels.Code
import QuantumSwitch.Circuits.Substitution
import QuantumSwitch.Circuits.Kraus

/-! # A physical one-query implementation on the entire query space -/

open QIT
noncomputable section
namespace QuantumSwitch.Code

variable {S : Type} [DecidableEq S] {a b : Register}

def outputWire (a b : Register) : Bool → Register
  | false => a
  | true => a.tensor b

variable (V : ReferenceIsometry a b) (τ : State a)

/-- The complementary outcome keeps the projected state and supplies a
separate dummy register. The code outcome needs no storage. -/
def instrument : Instrument b (outputWire a b) where
  op
    | false => compress V
    | true => (Circuit.insertDummy b τ).map.comp (outside V)
  cp := by
    rintro (_|_)
    · exact compress_cp V
    · exact MatrixMap.isCompletelyPositive_comp _ _
        (Circuit.insertDummy b τ).completelyPositive (outside_cp V)
  total := by
    intro ρ
    rw [Fintype.sum_bool, add_comm]
    change (compress V ρ).trace + ((Circuit.insertDummy b τ).map (outside V ρ)).trace = _
    rw [(Circuit.insertDummy b τ).tracePreserving _, total]

/-- Each outcome contains exactly one occurrence of s. -/
def oneQuery (s : S) : Circuit (Circuit.homPorts S a) b b {s} :=
  .branch (instrument (a := a) (b := b) V τ) (fun
    | false => (Circuit.call _ s).post (Z := b) (encode V)
    | true => (Circuit.once _ s b).post (Z := b) (Channel.traceOutLeft a b))

theorem run_oneQuery (s : S) (A : S → Channel a a) :
    (oneQuery (a := a) (b := b) V τ s).run (fun t => (A t).map) =
      (wrap V (A s)).map := by
  apply LinearMap.ext
  intro ρ
  rw [oneQuery, Circuit.run, LinearMap.sum_apply, Fintype.sum_bool, add_comm, wrap_apply]
  let U : Circuit.Filling (Circuit.homPorts S a) := fun t => (A t).map
  change (((Circuit.call (Circuit.homPorts S a) s).post (Z := b) (encode V)).run U)
      (compress V ρ) +
    (((Circuit.once (Circuit.homPorts S a) s b).post (Z := b) (Channel.traceOutLeft a b)).run U)
      ((Circuit.insertDummy b τ).map (outside V ρ)) = _
  rw [Circuit.run_post, Circuit.run_call, Circuit.run_post, Circuit.run_once]
  exact congrArg ((encode V).map ((A s).map (compress V ρ)) + ·)
    (Circuit.dummy_return τ (A s).map (A s).tracePreserving (outside V ρ))

def lower {X Y : Register} {Ω : Finset S}
    (c : Circuit (Circuit.homPorts S b) X Y Ω) :
    Circuit (Circuit.homPorts S a) X Y Ω :=
  c.substitute (oneQuery (a := a) (b := b) V τ)

theorem run_lower {X Y : Register} {Ω : Finset S}
    (c : Circuit (Circuit.homPorts S b) X Y Ω) (A : S → Channel a a) :
    (lower (a := a) (b := b) V τ c).run (fun s => (A s).map) =
      c.run (fun s => (wrap V (A s)).map) := by
  rw [lower, Circuit.run_substitute]
  apply Circuit.run_congr
  exact fun s _ => run_oneQuery (a := a) (b := b) V τ s A

end QuantumSwitch.Code
