import QuantumSwitch.QueryComplexity.Dilation
import Accuracy.Cut.Order
import Accuracy.TwoSidedCorrection.FixedOrder
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Accuracy note, Drafts 2 and 3, operational and asymptotic statements

The imports provide the model and the two schedule predicates. This file
does not import the proofs of the bounds. Quantification over a register
with at least two elements makes nonemptiness automatic. No dimension,
channel, allocation or tolerance determines the absolute constants.
-/

open QuantumSwitch.Accuracy Asymptotics
open scoped Topology
noncomputable section
namespace QuantumSwitch.Specifications.Note

/-- S2.2. The extra one in the optimum counts the call to B. -/
def oneQuery : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ (T : Register) [Nonempty T], 2 ≤ Fintype.card T →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      ∃ m n : ℕ, Qone T ε = ((m+1 : ℕ) : ℕ∞) ∧ D T ε = (n : ℕ∞) ∧
        b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (m : ℝ) ∧
        b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) ∧
        (m : ℝ) + 1 ≤ (Real.pi+2) * (Fintype.card T : ℝ)^2 / Real.sqrt ε ∧
        (n : ℝ) ≤ (Real.pi+2) * (Fintype.card T : ℝ)^2 / Real.sqrt ε

private def left {M N : ℕ} : Slots M N → Bool := Sum.elim (fun _ => true) (fun _ => false)

/-- S3.1. The lower bound allows an initial instrument. Each prescribed
order attains the upper bound, with a single call in the last block. -/
def twoBlocks : Prop :=
  (∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
    ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), Cut.Consecutive left c →
      c.Simulates ε → 0 < ε → ε ≤ 1/4 →
        b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ ((M+N : ℕ) : ℝ)) ∧
  (∀ T : Register, 2 ≤ Fintype.card T → ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    ∃ m : ℕ, ((m+1 : ℕ) : ℝ) ≤ (Real.pi+2) * (Fintype.card T : ℝ)^2 / Real.sqrt ε ∧
      (∃ c : SwitchCircuit T m 1, Cut.Prescribed left c ∧ c.Simulates ε) ∧
      (∃ c : SwitchCircuit T 1 m, Cut.Prescribed (Cut.other left) c ∧ c.Simulates ε))

/-- S3.2. The product inequality applies without a scheduling restriction. -/
def allocation : Prop :=
  (∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
    ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → 0 ≤ ε → ε ≤ 1/4 →
      b * (Fintype.card T:ℝ)^2 ≤ (M:ℝ)*N*Real.sqrt ε) ∧
  (∀ C : ℝ, 0 < C → ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
    ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → 0 < ε → ε ≤ 1/4 →
      min (M:ℝ) N ≤ C → b * (Fintype.card T:ℝ)^2 / Real.sqrt ε ≤ ((M+N : ℕ) : ℝ))

/-- S4.1. The named schedule is fixed even before choosing A and B. -/
def twoSided : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 0 < L₀ ∧
    ∀ T : Register, 2 ≤ Fintype.card T → ∀ L : ℕ, L₀ ≤ L →
      ∃ M N : ℕ, ((M + N : ℕ) : ℝ) ≤ C * (Fintype.card T : ℝ)^2 * L ∧
        ∃ (c : SwitchCircuit T M N) (order : List (Slots M N)),
          TwoSided.Follows c order ∧ c.Simulates (C * (L : ℝ)⁻¹ ^ 3)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ T : Register, 2 ≤ Fintype.card T →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      ∃ q, SwitchFeasible T ε q ∧ (q : ℝ) ≤ C * (Fintype.card T : ℝ)^2 / ε ^ (1/3 : ℝ))

/-- S5.1. The quantity is the product times the total budget times the error. -/
def mixed : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ d M N : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    ∀ c : SwitchCircuit (.dim d) M N, c.Simulates ε → b ≤ (M:ℝ) * N * (M + (N:ℝ)) * ε

/-- S5.2. The output-frame bound includes the fixed-accuracy term. -/
def frame : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    ∀ {M N : ℕ} (c : SwitchCircuit (.dim d) M N), c.Simulates ε →
      b * max ((d : ℝ)^2) ((d : ℝ)^(4/3 : ℝ) * ε^(-1/3 : ℝ)) ≤ ((M+N : ℕ) : ℝ)

/-- S5.3. The rare-activation bound is uniform in the same two parameters. -/
def rare : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    ∀ {M N : ℕ} (c : SwitchCircuit (.dim d) M N), c.Simulates ε →
      b * (d : ℝ)^2 * ε^(-1/4 : ℝ) ≤ ((M+N : ℕ) : ℝ)

abbrev Dimension := {d : ℕ // 2 ≤ d}

local instance (d : Dimension) : NeZero d.val := ⟨by have := d.property; omega⟩
def sw (d : Dimension) (ε : ℝ) : ℝ := (Q (.dim d.val) ε).toNat
def dil (d : Dimension) (ε : ℝ) : ℝ := (D (.dim d.val) ε).toNat

/-- Draft 2, S6.1. Include finiteness explicitly so the convention for infinity in
the conversion to a natural number cannot affect any asymptotic statement. -/
def separation : Prop :=
  oneQuery ∧
  (∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    Q (.dim d.val) ε ≠ ⊤ ∧
    b * max ((d.val : ℝ)^2 / ε^(1/4 : ℝ)) ((d.val : ℝ)^(4/3 : ℝ) / ε^(1/3 : ℝ))
      ≤ sw d ε ∧ sw d ε ≤ C * (d.val : ℝ)^2 / ε^(1/3 : ℝ)) ∧
  (∀ d : Dimension, sw d =Θ[𝓝[>] (0 : ℝ)] fun ε => ε ^ (-1/3 : ℝ)) ∧
  ((fun ε => ⨆ d : Dimension, sw d ε / dil d ε) =O[𝓝[>] (0 : ℝ)]
    fun ε => ε ^ (1/6 : ℝ))

/-- S5.5. The total is the cost of the given adaptive circuit.
The constant precedes both the integer dimension and the tolerance. -/
def uniformLower : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ {d M N : ℕ} {ε : ℝ}, 2 ≤ d → 0 < ε → ε ≤ 1/4 →
    ∀ c : SwitchCircuit (.dim d) M N, c.Simulates ε →
      a * (d : ℝ)^6 ≤ ((M + N : ℕ) : ℝ)^3 * ε

/-- S6.1, second line. The cost is finite and has matching bounds. -/
def optimalCost : Prop :=
  ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    Q (.dim d.val) ε ≠ ⊤ ∧
    b * (d.val : ℝ)^2 / ε^(1/3 : ℝ) ≤ sw d ε ∧
      sw d ε ≤ C * (d.val : ℝ)^2 / ε^(1/3 : ℝ)

/-- S6.1, third line. The lower and upper bounds hold at each dimension.
We check finiteness of both minima and strict positivity of the divisor. -/
def pointwiseRatio : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    Q (.dim d.val) ε ≠ ⊤ ∧ D (.dim d.val) ε ≠ ⊤ ∧ 0 < dil d ε ∧
    a * ε^(1/6 : ℝ) ≤ sw d ε / dil d ε ∧ sw d ε / dil d ε ≤ b * ε^(1/6 : ℝ)

/-- S6.1 together with its consequence for the supremum over dimensions. -/
def optimalSeparation : Prop :=
  oneQuery ∧ optimalCost ∧ pointwiseRatio ∧
  ((fun ε => ⨆ d : Dimension, sw d ε / dil d ε) =Θ[𝓝[>] (0 : ℝ)]
    fun ε => ε ^ (1/6 : ℝ))

end QuantumSwitch.Specifications.Note
