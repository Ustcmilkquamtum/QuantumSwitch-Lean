import QuantumSwitch.QueryComplexity.Provider
import QuantumSwitch.Circuits.Early
import QuantumSwitch.Circuits.Batch

/-!
# From a prepared program to a physical query bound

The input can be carried along untouched while the program is prepared.
In particular a parallel invocation on q subsystems can be implemented
by q individual named calls, without assumptions on the program state.
-/

open QIT

noncomputable section
namespace QuantumSwitch.DilationCircuit

variable {T E H R₀ : Register} {q : ℕ} {ε : ℝ}

abbrev Preparation (T H : Register) (q : ℕ) :=
  Circuit (Circuit.homPorts (Slots q 1) T) (.of Unit) (H.tensor H) (aNames q)

def programmed (c : Preparation T H q) (retrieve : Channel (T × H) (T × E)) :
    DilationCircuit T E q :=
  Provider.early (T := T) (W := T.tensor E) (H := H)
    ((c.withMemory T).pre (X := T) (Program.prepare T)) (Program.deliver retrieve) retrieve

theorem programmed_output (c : Preparation T H q) (retrieve : Channel (T × H) (T × E))
    (A : Channel T T) (R P : Register) (M : Channel ((T × E) × R) (T × P)) :
    output (programmed (E := E) c retrieve) A R P M =
      Program.joint (c.channel (fun _ => A)) retrieve M := by
  have he : ((c.withMemory T).pre (X := T) (Program.prepare T)).channel (fun _ => A) =
      ((c.channel (fun _ => A)).prod (Channel.idChannel T)).comp (Program.prepare T) := by
    apply Wires.channel_eq_of_map_eq
    change ((c.withMemory T).pre (X := T) (Program.prepare T)).run (fun _ => A.map) = _
    rw [Circuit.run_pre, Circuit.run_withMemory]
    rfl
  rw [output, programmed, Provider.early_joint, he]
  rfl

theorem of_preparation (μ : LawFamily T E) (c : Preparation T H q)
    (retrieve : Channel (T × H) (T × E))
    (h : ∀ (A : Channel T T) (R P : Register) (M : Channel ((T × E) × R) (T × P)),
      JointErrorAt (μ A) M (Program.joint (c.channel (fun _ => A)) retrieve M) ε) :
    DilationFeasible T E μ ε q := by
  refine ⟨programmed (E := E) c retrieve, ?_⟩
  intro A R P M
  rw [programmed_output]
  exact h A R P M

theorem of_program (μ : LawFamily T E) (U : Channel Unit (TensorPower T q × R₀))
    (V : Channel (TensorPower T q × R₀) (H × H)) (retrieve : Channel (T × H) (T × E))
    (h : ∀ (A : Channel T T) (R P : Register) (M : Channel ((T × E) × R) (T × P)),
      JointErrorAt (μ A) M
        (Program.joint (V.comp (((A.tensorPower q).prod (Channel.idChannel R₀)).comp U))
          retrieve M) ε) :
    DilationFeasible T E μ ε q := by
  obtain ⟨c,hc⟩ := Circuit.batch_size T (aNames q) q (by simp [aNames])
  let p : Preparation T H q :=
    ((c.withMemory R₀).pre (X := .of Unit) U).post (Z := H.tensor H) V
  refine of_preparation μ p retrieve ?_
  intro A R P M
  have he : p.channel (fun _ => A) =
      V.comp (((A.tensorPower q).prod (Channel.idChannel R₀)).comp U) := by
    apply Wires.channel_eq_of_map_eq
    change p.run (fun _ => A.map) = _
    unfold p
    rw [Circuit.run_post, Circuit.run_pre, Circuit.run_withMemory, hc]
    rfl
  rw [he]
  exact h A R P M

end QuantumSwitch.DilationCircuit
