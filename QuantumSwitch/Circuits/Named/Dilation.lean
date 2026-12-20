import QuantumSwitch.Circuits.Named.Positive
import QuantumSwitch.Circuits.Named.Staged
import QuantumSwitch.Stinespring.Reference.Criterion

/-!
# History-indexed controllers for two calls to a common dilation

The cost counts only ordinary oracle slots. There is exactly one
additional, uncharged name for the user's intervention. The output of
the named model is defined by the connected matrix map and tested
against the original law, with a single controller for all tests.
-/

open QIT
noncomputable section
namespace QuantumSwitch

open Circuit Intervention JointReference

variable {S : Type} [DecidableEq S] {p : S → Ports}
variable {T W X E : Register} {Ω : Finset S} {q : ℕ}

namespace StagedNamed

theorem exists_channel (d : StagedNamed p T W X Ω)
    (A : Boxes p) (R P : Register) (M : Channel (W × R) (T × P)) :
    ∃ G : Channel (X × R) (W × P), G.map = connect d (fun i => (A i).map) R P M.map := by
  obtain ⟨c,h⟩ := exists_provider d
  exact ⟨c.joint A R P M,(h.channel A R P M).symm⟩

def channel (d : StagedNamed p T W X Ω)
    (A : Boxes p) (R P : Register) (M : Channel (W × R) (T × P)) :
    Channel (X × R) (W × P) :=
  Classical.choose (exists_channel d A R P M)

theorem channel_map (d : StagedNamed p T W X Ω)
    (A : Boxes p) (R P : Register) (M : Channel (W × R) (T × P)) :
    (channel d A R P M).map = connect d (fun i => (A i).map) R P M.map :=
  Classical.choose_spec (exists_channel d A R P M)

theorem Same.channel_eq {d : StagedNamed p T W X Ω} {c : Provider p T W X Ω}
    (h : Same d c) (A : Boxes p) (R P : Register) (M : Channel (W × R) (T × P)) :
    StagedNamed.channel d A R P M = c.joint A R P M :=
  Wires.channel_eq_of_map_eq ((channel_map d A R P M).trans (h.channel A R P M))

theorem positive_provider [Nonempty W] (hp : ∀ s, Nonempty (p s).input)
    (c : Provider p T W X Ω) :
    ∃ d : StagedNamed p T W X Ω, d.Positive ∧ Same d c := by
  obtain ⟨b,hb⟩ := Intervention.compile c
  have hp' : ∀ s, Nonempty (ports p T W s).input := by
    rintro (_ | s)
    · exact ‹Nonempty W›
    · exact hp s
  obtain ⟨d,hd,he⟩ := Named.positive_circuit hp' b
  refine ⟨d,hd,fun A R P M => connect_eq d A R P M _ fun r s u v => ?_⟩
  rw [Named.run,he,Circuit.test_const]
  exact hb A R P M r s u v

end StagedNamed

abbrev NamedDilation (T E : Register) (q : ℕ) :=
  StagedNamed (Circuit.homPorts (Slots q 1) T) T (T.tensor E) T (aNames q)

namespace NamedDilation

def Simulates (d : NamedDilation T E q) (μ : LawFamily T E) (ε : ℝ) : Prop :=
  ∀ (A : Channel T T) (R P : Register) (M : Channel ((T × E) × R) (T × P))
    (ρ : State (T × R)),
    error (μ A) M (StagedNamed.channel d (fun _ => A) R P M) ρ ≤ ε

theorem simulates_iff {d : NamedDilation T E q} {c : DilationCircuit T E q}
    (h : StagedNamed.Same d c) (μ : LawFamily T E) (ε : ℝ) :
    Simulates d μ ε ↔ c.Simulates μ ε := by
  rw [DilationCircuit.iff_operational]
  unfold Simulates DilationCircuit.Operational DilationCircuit.output
  simp only [h.channel_eq]

theorem feasible (μ : LawFamily T E) (ε : ℝ) (q : ℕ) :
    DilationFeasible T E μ ε q ↔ ∃ d : NamedDilation T E q, Simulates d μ ε := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨d,hd⟩ := Provider.exists_named c
    exact ⟨d,(simulates_iff hd μ ε).mpr hc⟩
  · rintro ⟨d,hd⟩
    obtain ⟨c,hc⟩ := StagedNamed.exists_provider d
    exact ⟨c,(simulates_iff hc μ ε).mp hd⟩

theorem cost (μ : LawFamily T E) (ε : ℝ) :
    costFor T E μ ε =
      minimumCost (fun q => ∃ d : NamedDilation T E q, Simulates d μ ε) :=
  congrArg minimumCost (funext fun q => propext (feasible μ ε q))

theorem feasible_positive [Nonempty T] [Nonempty E] (μ : LawFamily T E) (ε : ℝ) (q : ℕ) :
    DilationFeasible T E μ ε q ↔
      ∃ d : NamedDilation T E q, d.Positive ∧ Simulates d μ ε := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨d,hd,he⟩ := StagedNamed.positive_provider (fun _ => inferInstance) c
    exact ⟨d,hd,(simulates_iff he μ ε).mpr hc⟩
  · rintro ⟨d,_,hd⟩
    exact (feasible μ ε q).mpr ⟨d,hd⟩

theorem canonical_cost [Nonempty T] (ε : ℝ) :
    D T ε = minimumCost (fun q =>
      ∃ d : NamedDilation T (T.tensor T) q, d.Positive ∧ Simulates d (canonical T) ε) :=
  congrArg minimumCost
    (funext fun q => propext (feasible_positive (canonical T) ε q))

end NamedDilation
end QuantumSwitch
