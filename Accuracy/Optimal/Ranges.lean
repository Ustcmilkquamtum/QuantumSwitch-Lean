import QuantumSwitch.QueryComplexity.Switch

/-!
# The two circuit estimates in Draft 3

The count q is the number of pairs in a padded schedule. The actual
simulator, with the original counts M and N, appears in each statement.
The parameters k are quantified at the level of the experiment. The
embedding into dimension d requires only room for the indicated blocks.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal

def load (q k : ℕ) : ℝ := (q : ℝ) / (k : ℝ)^2

def ModerateEstimate : Prop :=
  ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∃ k₀ : ℕ,
    ∀ {d k M N q : ℕ} {ε : ℝ}, k₀ ≤ k → 8*k ≤ d → 2 ≤ d →
      0 < ε → ε ≤ 1/4 → M + N ≤ q → 1 ≤ load q k → load q k ≤ δ * k →
      ∀ C : SwitchCircuit (.dim d) M N, C.Simulates ε →
        a ≤ (load q k)^3 * ε

def PrecisionEstimate : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∃ a : ℝ, 0 < a ∧ ∃ k₀ : ℕ,
    ∀ {d k M N q : ℕ} {ε : ℝ}, k₀ ≤ k → 8*K^2*k ≤ d → 2 ≤ d →
      0 < ε → ε ≤ 1/4 → M + N ≤ q → Real.sqrt k ≤ load q k →
      ∀ C : SwitchCircuit (.dim d) M N, C.Simulates ε →
        a ≤ ((load q k)^3 + k * (load q k)^2) * ε

/-- Theorem S5.5, with both variables under the same constant. -/
def UniformLower : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ {d M N : ℕ} {ε : ℝ}, 2 ≤ d → 0 < ε → ε ≤ 1/4 →
    ∀ C : SwitchCircuit (.dim d) M N, C.Simulates ε →
      a * (d : ℝ)^6 ≤ ((M + N : ℕ) : ℝ)^3 * ε

end QuantumSwitch.Accuracy.Optimal
