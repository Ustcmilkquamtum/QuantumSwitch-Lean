import Paper.Approximate
import Paper.Exact.Dilation

/-! # Letter Corollary 2 and the three clauses of Supplemental S4.1 -/

noncomputable section
namespace QuantumSwitch.Paper

variable {ε : ℝ}

/-- The single call to B in the reduction can be absorbed uniformly in d. -/
theorem absorb_extra {c d q : ℝ} (hc : 0 < c) (hd : 1 ≤ d) (hd' : 2/c ≤ d)
    (h : c*d^2 ≤ q+1) : c/2*d^2 ≤ q := by
  have hs : 2 ≤ c*d := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hd'
  have hh := mul_le_mul_of_nonneg_left (le_self_pow₀ hd (by decide : 2 ≠ 0)) hc.le
  linarith

theorem dilation_lower (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T : Register), d₀ ≤ Fintype.card T →
      ∀ (E : Register) (μ : LawFamily T E),
        (⌈c * (Fintype.card T:ℝ)^2⌉₊ : ℕ∞) ≤ costFor T E μ ε := by
  obtain ⟨c,hc,d₀,h⟩ := Lower.quadratic h₀ h₁
  refine ⟨c/2,by positivity,max (max d₀ 2) ⌈2/c⌉₊,?_⟩
  intro T hd E μ
  have hd' : 0 < Fintype.card T := by omega
  have : Nonempty T := Fintype.card_pos_iff.mp hd'
  apply le_minimumCost_iff.mpr
  rintro q ⟨P,hP⟩
  have hq := h T (by omega) _ (hP.toSwitch (basisVector (T := T) (Classical.arbitrary T)))
  rw [Nat.cast_add,Nat.cast_one] at hq
  exact Nat.ceil_le.mpr (absorb_extra hc (by exact_mod_cast hd')
    (Nat.ceil_le.mp (by omega)) hq)

/-- The matching upper bound uses one shared random environment rotation. -/
theorem dilation_theta (h₀ : 0 < ε) (h₁ : ε < 1/2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ (T : Register) [Nonempty T], d₀ ≤ Fintype.card T →
      (⌈c * (Fintype.card T:ℝ)^2⌉₊ : ℕ∞) ≤ D T ε ∧
      D T ε ≤ (⌊C * (Fintype.card T:ℝ)^2⌋₊ : ℕ∞) := by
  obtain ⟨c,hc,d₀,h⟩ := dilation_lower h₀ h₁
  refine ⟨c,upperConstant ε,hc,upperConstant_pos h₀,d₀,?_⟩
  intro T _ hd
  refine ⟨h T hd _ (canonical T),(Upper.dilation T h₀).trans (ENat.natCast_le_natCast.mpr ?_)⟩
  exact (Nat.le_succ _).trans (upper_arithmetic Fintype.card_pos h₀ h₁)

theorem common_dilation :
    (∀ d : ℕ, 2 ≤ d → ∀ (E : Register) (μ : LawFamily (.dim d) E),
      costFor (.dim d) E μ 0 = ⊤) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1/2 →
      ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (T : Register), d₀ ≤ Fintype.card T →
        ∀ (E : Register) (μ : LawFamily T E),
          (⌈c * (Fintype.card T:ℝ)^2⌉₊ : ℕ∞) ≤ costFor T E μ ε) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1/2 →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ (T : Register) [Nonempty T], d₀ ≤ Fintype.card T →
        (⌈c * (Fintype.card T:ℝ)^2⌉₊ : ℕ∞) ≤ D T ε ∧
        D T ε ≤ (⌊C * (Fintype.card T:ℝ)^2⌋₊ : ℕ∞)) :=
  ⟨fun _ => Exact.costFor_zero,fun _ => dilation_lower,fun _ => dilation_theta⟩

end QuantumSwitch.Paper
