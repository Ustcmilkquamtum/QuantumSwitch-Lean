import Accuracy.Allocation.Scale
import Accuracy.Allocation.Consequences
import Accuracy.Cut.Costs

/-! # Reducing the product theorem to the physical two-color experiments -/

open QIT
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation

/-- The same history and raw coefficients must serve the entire matrix ball. -/
def Experiments : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T : Register} {M N : ℕ} {ε p : ℝ}
    (C : Layout I T) (c : SwitchCircuit T M N), c.Simulates ε →
    0 < N → 0 < ε → (N:ℝ)*ε ≤ 1 → 0 < p → p ≤ 1/4 → M*p ≤ dim I →
      ∃ H : History, ∃ W : CMatrix (Pair I) → SlotsMap I T H,
        factorized C W ∧ ∀ Z, ‖Z‖ ≤ 1/2 →
          Tests C (W Z) Z N p ε 65536 ∧ PhysicalProperties C (W Z) Z M N p

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {T : Register}
  {M N : ℕ} {p ε b : ℝ} {c : SwitchCircuit T M N}

theorem allocation_weight (h : Experiments) (C : Layout I T) (hs : c.Simulates ε)
    (hN : 0 < N) (hε : 0 < ε) (he : ε ≤ 1/4) (hn : 1000000000000 ≤ dim I) :
    γ * weight M (dim I) ≤ N * Real.sqrt ε := by
  have ha := dim_pos I
  have hp := weight_pos M ha
  have hp' := weight_le M ha
  have hm := mul_weight M ha
  by_contra! hl
  have hw := small_product hε.le he (Nat.cast_nonneg N) hp' hl.le
  obtain ⟨H,W,hf,hw⟩ := h C c hs hN hε hw hp hp'
    (hm.trans (mul_le_of_le_one_left ha.le (by linarith [γ_small])))
  exact hl.not_ge (obstruction hε.le hp (by linarith) hn hm hf hw).le

def rate (b : ℝ) := min (largeRate b) (Cut.mixedRate / 5000001^2)

theorem rate_pos (hb : 0 < b) : 0 < rate b :=
  lt_min (largeRate_pos hb) (div_pos Cut.mixedRate_pos (by norm_num))

theorem ordered (h : Experiments) (hb : 0 < b) (hd : 2 ≤ Fintype.card T)
    (ho : N ≤ M) (hs : c.Simulates ε) (hε : 0 ≤ ε) (he : ε ≤ 1/4)
    (hq : b * (Fintype.card T:ℝ)^2 ≤ ((M+N:ℕ):ℝ)) :
    rate b * (Fintype.card T:ℝ)^2 ≤ (M:ℝ) * N * Real.sqrt ε := by
  by_cases hl : 5000001 ≤ Fintype.card T
  · let _ : Nonempty (Fin (k (Fintype.card T))) :=
      ⟨⟨0,by have := k_large hl; omega⟩⟩
    have hpos : 0 < ε := by
      refine lt_of_le_of_ne hε ?_
      rintro rfl
      have hh := Cut.mixed hd hs hε he
      rw [mul_zero] at hh
      exact Lower.qubitConstant_pos.not_ge hh
    have hw := allocation_weight h (layout T (by omega)) hs
      (Cut.query_counts hd hs he).2 hpos he (sector_lower hl)
    rw [Nat.cast_add] at hq
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (combine hb hl (Nat.cast_nonneg N) (Nat.cast_le.mpr ho) hq hw)
  · have hd' : (Fintype.card T:ℝ) ≤ 5000001 := by
      exact_mod_cast le_of_not_ge hl
    refine le_trans ?_ (Cut.mixed_product hd hs hε he)
    refine (mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2)
      (sq_nonneg _) (div_pos Cut.mixedRate_pos (by norm_num : (0:ℝ) < 5000001^2)).le).trans_eq ?_
    rw [div_mul_cancel₀ _ (by norm_num)]

theorem product_of (h : Experiments) :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M N : ℕ} {ε : ℝ} (c : SwitchCircuit T M N), c.Simulates ε → 0 ≤ ε → ε ≤ 1/4 →
        b * (Fintype.card T:ℝ)^2 ≤ (M:ℝ)*N*Real.sqrt ε := by
  obtain ⟨a,ha,hq⟩ := Cut.fixed
  refine ⟨rate a,rate_pos ha,?_⟩
  intro T hd M N ε c hs hε he
  refine by_order (fun d hle ht => ?_) hs
  exact ordered h ha hd hle ht hε he (hq T hd d ht he)

end QuantumSwitch.Accuracy.Allocation
