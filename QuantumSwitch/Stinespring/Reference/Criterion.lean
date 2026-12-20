import QuantumSwitch.Stinespring.Reference.Provider
import QuantumSwitch.Stinespring.Reference.Law
import QuantumSwitch.QueryComplexity.Dilation

/-!
# Equivalence of the two formulations of the joint test

Supplement S4 and Accuracy Note (3) allow the user to keep the external
reference inside the two memory registers. The model exposes a separate
spectator. The same channel-dependent law, provider and query inventory
work in either formulation.
-/

open QIT
noncomputable section
namespace QuantumSwitch

open JointReference

variable {T E : Register} {q : ℕ} {ε : ℝ}

set_option maxHeartbeats 600000 in
/-- Equivalence at any fixed ordinary filling. The timing of the user
handoff and the size of the provider's hidden memory can vary by branch. -/
theorem Provider.iff_operational {I : Type} [DecidableEq I] {p : I → Ports} {Ω : Finset I}
    (c : Provider p T (T.tensor E) T Ω) (F : Circuit.Boxes p)
    {A : Channel T T} (μ : DilationLaw A E) (ε : ℝ) :
    (∀ (R P : Register) (M : Channel ((T × E) × R) (T × P)),
      JointErrorAt μ M (c.joint F R P M) ε) ↔
    (∀ (R P : Register) (M : Channel ((T × E) × R) (T × P)) (ρ : State (T × R)),
      error μ M (c.joint F R P M) ρ ≤ ε) := by
  constructor
  · intro h R P M ρ
    rw [error_trivial]
    exact h R P M Unit (trivial ρ)
  · intro h R P M S _ _ ρ
    have he := h (R.tensor (.of S)) (P.tensor (.of S)) (enlarge S M) (regroupState S ρ)
    have hΓ := joint_enlarge F R P M S c
    exact (error_enlarge μ M (c.joint F R P M) S
      (c.joint F (R.tensor (.of S)) (P.tensor (.of S)) (enlarge S M)) hΓ ρ).symm.le.trans he

/-- The input state has just the two registers TR. The intervention can
use the entire early environment and can return a different memory P. -/
def DilationCircuit.Operational (c : DilationCircuit T E q) (μ : LawFamily T E) (ε : ℝ) : Prop :=
  ∀ (A : Channel T T) (R P : Register) (M : Channel ((T × E) × R) (T × P)) (ρ : State (T × R)),
    error (μ A) M (c.output A R P M) ρ ≤ ε

theorem DilationCircuit.iff_operational (c : DilationCircuit T E q)
    (μ : LawFamily T E) (ε : ℝ) :
    c.Simulates μ ε ↔ c.Operational μ ε := by
  unfold Simulates Operational output
  exact forall_congr' fun A => Provider.iff_operational c (fun _ => A) (μ A) ε

theorem feasible_iff_operational (μ : LawFamily T E) (ε : ℝ) (q : ℕ) :
    DilationFeasible T E μ ε q ↔ ∃ c : DilationCircuit T E q, c.Operational μ ε :=
  exists_congr fun c => DilationCircuit.iff_operational c μ ε

theorem costFor_operational (μ : LawFamily T E) (ε : ℝ) :
    costFor T E μ ε =
      minimumCost (fun q => ∃ c : DilationCircuit T E q, c.Operational μ ε) :=
  congrArg minimumCost (funext fun q => propext (feasible_iff_operational μ ε q))

theorem D_operational [Nonempty T] (ε : ℝ) :
    D T ε = minimumCost (fun q =>
      ∃ c : DilationCircuit T (T.tensor T) q, c.Operational (canonical T) ε) :=
  costFor_operational (canonical T) ε

end QuantumSwitch
