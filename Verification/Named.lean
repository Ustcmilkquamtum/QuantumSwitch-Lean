import QuantumSwitch.Circuits.Named.Switch
import QuantumSwitch.Circuits.Named.Dilation
import QuantumSwitch.Circuits.Named.BudgetProvider
import QuantumSwitch.Circuits.Named.Completion
import QuantumSwitch.Circuits.Named.Expose
import QuantumSwitch.Circuits.Named.Total
import QuantumSwitch.Circuits.Named.Paths
import QuantumSwitch.Circuits.Named.Extraction
import QuantumSwitch.Stinespring.Reference.Room
import Verification.Audit

/-! # Full history normalization, the extra intervention, and costs -/

open QuantumSwitch QIT

section
variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {T W X Y : Register} {Ω : Finset S}

/-- The controller can be selected before the tests and the reference. -/
example (c : Circuit p X Y Ω) :
    ∃ d : Named p X Y Ω, ∀ (A : Circuit.Filling p) (R : Register),
      Circuit.extend R (d.run A) = (c.withMemory R).run A :=
  c.exists_named_reference

example (f : Circuit.Filling p → MatrixMap X Y) :
    (∃ d : Named p X Y Ω, ∀ A, d.run A = f A) ↔
      (∃ c : Circuit p X Y Ω, ∀ A, c.run A = f A) :=
  named_iff_circuit f

example (f : Circuit.Filling p → ∀ R P : Register,
    MatrixMap (W × R) (T × P) → MatrixMap (X × R) (W × P)) :
    (∃ d : StagedNamed p T W X Ω, ∀ A R P M, StagedNamed.connect d A R P M = f A R P M) ↔
      (∃ c : Provider p T W X Ω, ∀ A R P M, c.linear A R P M = f A R P M) :=
  stagedNamed_iff_provider f

example (c : Provider p T W X Ω) :
    ∃ d : StagedNamed p T W X Ω, ∀ (A : Circuit.Boxes p) (R P : Register)
      (M : Channel (W × R) (T × P)) (Z : Type) [Fintype Z] [DecidableEq Z],
        Circuit.extend Z (StagedNamed.connect d (fun i => (A i).map) R P M.map) =
          ((c.joint A R P M).prod (Channel.idChannel Z)).map := by
  obtain ⟨d,h⟩ := c.exists_named
  exact ⟨d,fun A R P M Z _ _ => h.reference A R P M Z⟩

example [Nonempty T] (M N : ℕ) :
    (∃ c : SwitchCircuit T M N, c.Exact) ↔
      ∃ d : NamedSwitch T M N, d.Positive ∧ NamedSwitch.Exact d :=
  NamedSwitch.exact_iff

example [Nonempty T] (E : Register) :
    Nonempty (LawFamily T E) ↔ Fintype.card T ^ 2 ≤ Fintype.card E :=
  LawFamily.exists_iff

end

run_cmd do
  for n in [``Instrument.zero_of_positive, ``Instrument.total_iff_positive,
    ``Instrument.complete_selected, ``Instrument.complete_other, ``Instrument.complete_reference,
    ``Instrument.expose_diagonal_reference, ``Instrument.expose_cross_reference,
    ``Circuit.test_isolate, ``Circuit.path_normalization,
    ``Circuit.test_const, ``Named.test_toCircuit, ``Named.run_toCircuit,
    ``Named.write_tp, ``Named.read_self, ``Named.read_cross, ``Named.read_sum, ``Named.read_extend,
    ``Named.read_collapse, ``Named.fuse, ``Named.ready, ``Circuit.normalize,
    ``Circuit.exists_named_reference, ``Named.exists_circuit_reference, ``named_iff_circuit,
    ``Named.extraction, ``Named.extraction_reference,
    ``Named.positive_circuit, ``Bounded.run_discard, ``Bounded.complete, ``Bounded.complete_named,
    ``Circuit.as_bounded, ``Provider.linear_joint, ``Intervention.block_inj,
    ``Intervention.block_intervene, ``Intervention.compile, ``Intervention.decode,
    ``StagedNamed.connect_eq, ``StagedNamed.exists_provider, ``StagedNamed.Same.reference,
    ``Provider.exists_named, ``stagedNamed_iff_provider, ``StagedNamed.positive_provider,
    ``BoundedProvider.complete, ``BoundedProvider.complete_named, ``Provider.as_bounded,
    ``NamedSwitch.output_map, ``NamedSwitch.exact_iff, ``NamedSwitch.simulates_iff,
    ``NamedSwitch.cost, ``NamedSwitch.cost_one, ``LawFamily.dimension, ``LawFamily.exists_iff,
    ``NamedDilation.feasible, ``NamedDilation.cost, ``NamedDilation.feasible_positive,
    ``NamedDilation.canonical_cost] do
    Verification.checkTheorem n
