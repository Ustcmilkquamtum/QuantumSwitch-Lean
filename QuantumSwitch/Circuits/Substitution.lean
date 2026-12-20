import QuantumSwitch.Circuits.Memory

/-! # One-for-one substitution of whole query circuits

The replacement has to act on the entire original query space. The
constructor preserves each name, including on a branch with a dummy call.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Circuit

variable {S : Type} [DecidableEq S] {p q : S → Ports}
variable {X Y : Register} {Ω : Finset S}

abbrev Replacement {S : Type} [DecidableEq S] (p q : S → Ports) :=
  ∀ s, Circuit q (p s).input (p s).output {s}

/-- Substitute one named call for each original call, without affecting the
choice of which occurrence to use at any intermediate history. -/
def substitute {X Y : Register} {Ω : Finset S} (c : Circuit p X Y Ω)
    (D : Replacement p q) : Circuit q X Y Ω :=
  match c with
  | finish E => finish E
  | query s h R next =>
    (((D s).withMemory R).seq (next.substitute D) (Finset.disjoint_singleton_left.mpr h)).castSlots
      (Finset.singleton_union _ _)
  | branch M next => branch M (fun i => (next i).substitute D)

theorem run_substitute (c : Circuit p X Y Ω) (D : Replacement p q) (A : Filling q) :
    (c.substitute D).run A = c.run (fun s => (D s).run A) := by
  induction c with
  | finish E => rfl
  | query s h R next ih =>
    rw [substitute, run_castSlots, run_seq, run_withMemory, ih, run]
  | branch M next ih =>
    rw [substitute, run, run]
    exact Finset.sum_congr rfl fun i _ => by rw [ih]

end QuantumSwitch.Circuit
