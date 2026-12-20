import Accuracy.Lower.Encoded.ResetTypes
import Accuracy.Lower.Encoded.Inventory
import QuantumSwitch.Circuits.Substitution

/-!
# A one-for-one code reduction of the promised reset queries

The preparatory and final operations are independent of the unknown
active channels. Every query name in the code-space circuit is kept.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT
open QuantumSwitch.Code (encode decode decode_encode)

variable {a b : Register} {S : Type} [DecidableEq S]
    (V : ReferenceIsometry a b) (σ : State a)

def inside (s : S) : Circuit (Circuit.homPorts S b) a a {s} :=
  ((Circuit.call (Circuit.homPorts S b) s).pre (X := a) (encode V)).post
    (Z := a) (decode V σ)

theorem inside_run (s : S) (F : S → Channel b b) (A : Channel a a)
    (h : F s = reset V σ A) :
    (inside (a := a) (b := b) V σ s).run (fun i => (F i).map) = A.map := by
  rw [inside,Circuit.run_post,Circuit.run_pre,Circuit.run_call,h]
  apply LinearMap.ext
  intro ρ
  simp only [LinearMap.comp_apply,reset,Wires.comp_map,decode_encode]

variable {M N : ℕ}

def useCode (d : SwitchCircuit a M N) :
    Circuit (Circuit.homPorts (Slots M N) b) a.controlled a.controlled Finset.univ :=
  d.substitute (inside (a := a) (b := b) V σ)

theorem useCode_run (d : SwitchCircuit a M N) (A B : Channel a a) :
    (useCode (a := a) (b := b) V σ d).run
      (fun i => (Sum.elim (fun _ => reset V σ A) (fun _ => reset V σ B) i).map) =
        (d.output A B).map := by
  rw [useCode,Circuit.run_substitute]
  apply Circuit.run_congr
  let F : Slots M N → Channel b b := Sum.elim (fun _ => reset V σ A) (fun _ => reset V σ B)
  rintro (s | s) _
  · exact inside_run (a := a) (b := b) V σ _ F A rfl
  · exact inside_run (a := a) (b := b) V σ _ F B rfl

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
