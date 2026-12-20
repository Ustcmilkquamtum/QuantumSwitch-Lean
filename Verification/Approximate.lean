import Paper.CommonDilation
import Verification.Audit

/-! # Letter Theorem 2 and Corollary 2, including the qubit and all-law clauses -/

open QuantumSwitch QuantumSwitch.Paper

example (ε : ℝ) (hp : 0 < ε) (he : ε < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (⌈c * (4:ℝ)^n⌉₊ : ℕ∞) ≤ Q (.dim (2^n)) ε ∧
      Q (.dim (2^n)) ε ≤ (⌊C * (4:ℝ)^n⌋₊ : ℕ∞) := qubit_theta hp he

example (ε : ℝ) (hp : 0 < ε) (he : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T : Register), d₀ ≤ Fintype.card T →
      ∀ E (μ : LawFamily T E), (⌈c * (Fintype.card T:ℝ)^2⌉₊ : ℕ∞) ≤ costFor T E μ ε :=
  dilation_lower hp he

run_cmd do
  for n in [``exponential,``upper_arithmetic,``theta,
    ``qubit_theta,``theorem_two,``absorb_extra,
    ``dilation_lower,``dilation_theta,``common_dilation] do
    Verification.checkTheorem n
