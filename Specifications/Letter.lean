import QuantumSwitch.QueryComplexity.Dilation

/-!
# The four statements in the Letter

This file imports the shared model alone. It uses no results from either
manuscript. The exact statements quantify over both call counts and over
every law family, respectively. The only error in this file is the complete
error of the model, including the intervention for the dilation problem.
-/

namespace QuantumSwitch.Specifications.Letter

/-- T1. Equality of the full linear maps includes every reference extension. -/
def exactSwitch : Prop :=
  ∀ d M N : ℕ, 2 ≤ d → ∀ c : SwitchCircuit (.dim d) M N,
    ¬ ∀ A B : QIT.Channel (Fin d) (Fin d), (c.output A B).map = (qSwitch A B).map

/-- C1. The forbidden resource supplies two uses with the same hidden draw. -/
def exactDilation : Prop :=
  ∀ d q : ℕ, 2 ≤ d → ∀ (E : Register) (μ : LawFamily (.dim d) E),
    ¬ ∃ p : DilationCircuit (.dim d) E q, DilationCircuit.Simulates p μ 0

/-- T2. Existence at every positive tolerance and optimal cost at fixed high accuracy. -/
def approximateSwitch : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε →
    ∃ q : ℕ, SwitchFeasible (.dim d) ε q ∧ (q:ℝ) ≤ C * (d:ℝ)^2 / ε) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ,
    ∀ d : ℕ, d₀ ≤ d → (⌈c * (d:ℝ)^2⌉₊ : ℕ∞) ≤ Q (.dim d) ε ∧
      Q (.dim d) ε ≤ (⌊C * (d:ℝ)^2⌋₊ : ℕ∞))

/-- C2. The lower bound applies to arbitrary channel-dependent laws.
The matching upper bound is for the canonical common Haar law. -/
def approximateDilation : Prop :=
  (∀ ε : ℝ, 0 < ε → ε < 1/2 →
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ T : Register, d₀ ≤ Fintype.card T →
      ∀ (E : Register) (μ : LawFamily T E),
        (⌈c * (Fintype.card T:ℝ)^2⌉₊ : ℕ∞) ≤ costFor T E μ ε) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1/2 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ (T : Register) [Nonempty T], d₀ ≤ Fintype.card T →
      (⌈c * (Fintype.card T:ℝ)^2⌉₊ : ℕ∞) ≤ D T ε ∧
      D T ε ≤ (⌊C * (Fintype.card T:ℝ)^2⌋₊ : ℕ∞))

end QuantumSwitch.Specifications.Letter
