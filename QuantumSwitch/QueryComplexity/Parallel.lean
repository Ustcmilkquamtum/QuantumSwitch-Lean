import QuantumSwitch.QueryComplexity.Program

/-!
# A witness for placing the A block before the first output

All fields are chosen without seeing either box. The only occurrence of
the unknown A in the preparation is A.tensorPower q. The intervention used
in the switch makes one B query after the first retrieval.
-/

open QIT
noncomputable section

namespace QuantumSwitch

structure ParallelProgram (T E : Register) (q : ℕ) where
  memory : Register
  bank : Register
  before : Channel Unit (TensorPower T q × memory)
  after : Channel (TensorPower T q × memory) (bank × bank)
  retrieve : Channel (T × bank) (T × E)

namespace ParallelProgram

variable {T E : Register} {q : ℕ} {μ : LawFamily T E} {ε : ℝ}

def prepare (p : ParallelProgram T E q) (A : Channel T T) : Channel Unit (p.bank × p.bank) :=
  p.after.comp (((A.tensorPower q).prod (Channel.idChannel p.memory)).comp p.before)

def Simulates (p : ParallelProgram T E q) (μ : LawFamily T E) (ε : ℝ) : Prop :=
  ∀ (A : Channel T T) (R P : Register) (M : Channel ((T × E) × R) (T × P)),
    JointErrorAt (μ A) M (Program.joint (p.prepare A) p.retrieve M) ε

def switch (p : ParallelProgram T E q) (φ : PureVector T) (A B : Channel T T) :
    Channel (Fin 2 × T) (Fin 2 × T) :=
  (ABA.finish T E).comp
    ((Program.joint (p.prepare A) p.retrieve (ABA.intervene E B)).comp (ABA.prepare φ))

theorem Simulates.switch_bound {p : ParallelProgram T E q}
    (h : p.Simulates μ ε) (φ : PureVector T) (A B : Channel T T) :
    CompleteBound (p.switch φ A B) (qSwitch A B) ε :=
  ABA.transfer φ A B (μ A) _ ε (h A T.controlled (T.controlled.tensor E) (ABA.intervene E B))

theorem Simulates.feasible {p : ParallelProgram T E q} (h : p.Simulates μ ε) :
    DilationFeasible T E μ ε q :=
  DilationCircuit.of_program (H := p.bank) (R₀ := p.memory) μ p.before p.after p.retrieve h

theorem Simulates.one {p : ParallelProgram T E q} (h : p.Simulates μ ε) (φ : PureVector T) :
    OneFeasible T ε (q + 1) := by
  obtain ⟨c,hc⟩ := h.feasible
  exact ⟨q,rfl,c.toSwitch φ,hc.toSwitch φ⟩

theorem Simulates.cost {p : ParallelProgram T E q} (h : p.Simulates μ ε) :
    costFor T E μ ε ≤ ↑q :=
  minimumCost_le h.feasible

theorem Simulates.cost_one {p : ParallelProgram T E q} (h : p.Simulates μ ε) (φ : PureVector T) :
    Qone T ε ≤ ((q + 1 : ℕ) : ℕ∞) :=
  minimumCost_le (h.one φ)

end ParallelProgram
end QuantumSwitch
