import QuantumSwitch.Circuits.Named.Positive

/-!
# S2.1 directly in the next-name grammar

All intermediate classical refinements of the retained tree can be
absorbed into the next-name instruments. The same resulting controller
works with arbitrary independent fillings of retained slots and every
reference extension.
-/

open QIT
noncomputable section
namespace QuantumSwitch.Named
open Circuit

variable {S : Type} [DecidableEq S] {p : S → Ports} {Ω : Finset S}
variable {X Y P F : Register}

/-- The deleted slots may contain any fixed known channels. -/
theorem extraction (c : Named p X Y Ω) (K : Finset S) (hK : K ⊆ Ω)
    (D : Boxes p) (E : Channel P X) (L : Channel Y F) :
    ∃ d : Named p P F K, ∀ A : Filling p, d.run A =
      L.map.comp ((c.run (fun s => if s ∈ K then A s else (D s).map)).comp E.map) := by
  obtain ⟨b,hb⟩ := Circuit.extraction (P := P) (F := F) c.toCircuit K hK D E L
  obtain ⟨d,hd⟩ := b.exists_named
  exact ⟨d,fun A => by rw [hd,hb,run_toCircuit]⟩

/-- In physical dimensions all private memory can be inhabited. -/
theorem extraction_reference [Nonempty F] (hp : ∀ s, Nonempty (p s).input)
    (c : Named p X Y Ω) (K : Finset S) (hK : K ⊆ Ω)
    (D : Boxes p) (E : Channel P X) (L : Channel Y F) :
    ∃ d : Named p P F K, d.Positive ∧ ∀ (A : Filling p) (R : Register),
      extend R (d.run A) =
        (extend R L.map).comp ((extend R
          (c.run (fun s => if s ∈ K then A s else (D s).map))).comp (extend R E.map)) := by
  obtain ⟨b,hb⟩ := extraction (P := P) (F := F) c K hK D E L
  obtain ⟨d,hd,he⟩ := positive hp b inferInstance
  refine ⟨d,hd,fun A R => ?_⟩
  have he' : d.run A = b.run A := he (fun _ => A)
  rw [he',hb,extend_comp,extend_comp]

end QuantumSwitch.Named
