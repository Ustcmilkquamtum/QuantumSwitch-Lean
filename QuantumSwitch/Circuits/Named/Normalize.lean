import QuantumSwitch.Circuits.Named.Fuse
import QuantumSwitch.Circuits.Named.Ready

/-!
# Equivalence of the two QC–CC grammars

The tree produced by normalization is chosen before the test or any
reference register. The equality holds for independent, possibly
nonphysical linear fillings and for each observable name history.
-/

open QIT
noncomputable section
namespace QuantumSwitch

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {X Y : Register} {Ω : Finset S}

theorem Circuit.normalize (c : Circuit p X Y Ω) :
    ∃ d : Named p X Y Ω, ∀ A : Circuit.Test p, d.test A = c.test A := by
  classical
  induction c with
  | finish D => exact ⟨.finish D, fun _ => rfl⟩
  | query s hs R next ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨b,hb⟩ := Named.ready s hs R d
    exact ⟨b, fun A => by rw [hb, hd, test]⟩
  | branch M next ih =>
    choose d hd using ih
    obtain ⟨b,hb⟩ := Named.fuse M d
    exact ⟨b, fun A => by rw [hb, test]; exact Finset.sum_congr rfl fun i _ => by rw [hd]⟩

theorem Circuit.exists_named (c : Circuit p X Y Ω) :
    ∃ d : Named p X Y Ω, ∀ A : Circuit.Filling p, d.run A = c.run A := by
  obtain ⟨d,h⟩ := c.normalize
  exact ⟨d, fun A => (h fun _ => A).trans (c.test_const A)⟩

theorem Circuit.exists_named_reference (c : Circuit p X Y Ω) :
    ∃ d : Named p X Y Ω, ∀ (A : Circuit.Filling p) (R : Register),
      Circuit.extend R (d.run A) = (c.withMemory R).run A := by
  obtain ⟨d,h⟩ := c.exists_named
  exact ⟨d, fun A R => by rw [h, Circuit.run_withMemory]⟩

theorem Named.exists_circuit_reference (d : Named p X Y Ω) :
    ∃ c : Circuit p X Y Ω, ∀ (A : Circuit.Filling p) (R : Register),
      (c.withMemory R).run A = Circuit.extend R (d.run A) :=
  ⟨d.toCircuit, fun A R => by rw [Circuit.run_withMemory, run_toCircuit]⟩

theorem named_iff_circuit (f : Circuit.Filling p → MatrixMap X Y) :
    (∃ d : Named p X Y Ω, ∀ A, d.run A = f A) ↔
      (∃ c : Circuit p X Y Ω, ∀ A, c.run A = f A) := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d.toCircuit, fun A => (d.run_toCircuit A).trans (hd A)⟩
  · rintro ⟨c,hc⟩
    obtain ⟨d,h⟩ := c.exists_named
    exact ⟨d,fun A => (h A).trans (hc A)⟩

end QuantumSwitch
