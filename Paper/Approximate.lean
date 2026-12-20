import Paper.Lower.Quadratic
import Paper.Upper.Complexity

/-! # Letter Theorem 2 and Supplement S3.10 -/

open Real
noncomputable section
namespace QuantumSwitch.Paper

variable {ε : ℝ}

/-- The displayed ceiling bound of S3.10, for the total number of queries. -/
theorem exponential (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (⌈c * (d:ℝ)^2⌉₊ : ℕ∞) ≤ QuantumSwitch.Q (.dim d) ε ∧
      QuantumSwitch.Q (.dim d) ε ≤ ((2 * ⌈4 * π^2 * (d:ℝ)^2 / ε⌉₊ + 1 : ℕ) : ℕ∞) := by
  obtain ⟨c,hc,d₀,h⟩ := Lower.quadratic_cost h₀ h₁
  refine ⟨c,hc,max d₀ 2,?_⟩
  intro d hd
  have : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have he : Fintype.card (Register.dim d) = d := Fintype.card_fin _
  have hd' : d₀ ≤ Fintype.card (Register.dim d) := by rw [he]; omega
  simpa only [he,Upper.queries] using And.intro (h (.dim d) hd') (Upper.switch_bound (.dim d) h₀)

def upperConstant (ε : ℝ) : ℝ := (8 * π^2 + 3) / ε

theorem upperConstant_pos (h₀ : 0 < ε) : 0 < upperConstant ε := by
  unfold upperConstant
  positivity

theorem upper_arithmetic {d : ℕ} (hd : 0 < d) (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    Upper.queries d ε + 1 ≤ ⌊upperConstant ε * (d:ℝ)^2⌋₊ := by
  apply Nat.le_floor
  refine (Upper.query_arithmetic hd h₀ (by linarith)).trans_eq ?_
  unfold upperConstant
  ring

/-- Integer bounds with the error-dependent constants outside the quantifier over d. -/
theorem theta (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (⌈c * (d:ℝ)^2⌉₊ : ℕ∞) ≤ QuantumSwitch.Q (.dim d) ε ∧
      QuantumSwitch.Q (.dim d) ε ≤ (⌊C * (d:ℝ)^2⌋₊ : ℕ∞) := by
  obtain ⟨c,hc,d₀,h⟩ := exponential h₀ h₁
  refine ⟨c,upperConstant ε,hc,upperConstant_pos h₀,max d₀ 2,?_⟩
  intro d hd
  obtain ⟨hl,hu⟩ := h d (by omega)
  exact ⟨hl,hu.trans (ENat.natCast_le_natCast.mpr (upper_arithmetic (by omega) h₀ h₁))⟩

theorem qubit_theta (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (⌈c * (4:ℝ)^n⌉₊ : ℕ∞) ≤ QuantumSwitch.Q (.dim (2^n)) ε ∧
      QuantumSwitch.Q (.dim (2^n)) ε ≤ (⌊C * (4:ℝ)^n⌋₊ : ℕ∞) := by
  obtain ⟨c,C,hc,hC,d₀,h⟩ := theta h₀ h₁
  refine ⟨c,C,hc,hC,d₀,?_⟩
  intro n hn
  have he : (((2^n:ℕ):ℝ))^2 = (4:ℝ)^n := by
    push_cast
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  simpa only [he] using h (2^n) (hn.trans (Nat.lt_two_pow_self : n < 2^n).le)

theorem theorem_two :
    (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε →
      ∃ q : ℕ, SwitchFeasible (.dim d) ε q ∧ (q:ℝ) ≤ C * (d:ℝ)^2 / ε) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ,
      ∀ d : ℕ, d₀ ≤ d → (⌈c * (d:ℝ)^2⌉₊ : ℕ∞) ≤ QuantumSwitch.Q (.dim d) ε ∧
        QuantumSwitch.Q (.dim d) ε ≤ (⌊C * (d:ℝ)^2⌋₊ : ℕ∞)) :=
  ⟨Upper.uniform,fun _ => theta⟩

end QuantumSwitch.Paper
