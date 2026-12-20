import Accuracy.Cut.Dimension
import Accuracy.Cut.Costs
import Accuracy.Upper.Ports

/-!
# Accuracy note, Theorem S2.2, one occurrence of the other channel

The lower bound counts only the M calls to A, even though the minimum
Qone charges M+1 calls. This gives the D lower bound with no subtractive
constant. The same positive absolute constant works throughout the stated
range of dimension and error.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.OneQuery
open Cut Score

variable {T : Register} {M : ℕ} {ε : ℝ}

def rateFor (b : ℝ) :=
  min (rate 28 / 9) (min (mixedRate / 16) (b * Real.sqrt (threshold 28) / 2))

theorem rateFor_pos {b : ℝ} (hb : 0 < b) : 0 < rateFor b := by
  unfold rateFor
  have := rate_pos 28
  have := mixedRate_pos
  have := threshold_pos 28
  positivity

theorem circuit :
    ∃ b : ℝ, 0 < b ∧ ∀ T : Register, 2 ≤ Fintype.card T →
      ∀ {M : ℕ} {ε : ℝ} (c : SwitchCircuit T M 1), c.Simulates ε →
        0 < ε → ε ≤ 1/4 → b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (M : ℝ) := by
  obtain ⟨b,hb,hq⟩ := fixed
  refine ⟨rateFor b,rateFor_pos hb,?_⟩
  intro T hd M ε c h hε he
  have hp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have mr := rateFor_pos hb
  by_cases hs : ε ≤ threshold 28
  · by_cases hl : 5 ≤ Fintype.card T
    · refine le_trans ?_ (one_large hl h hε hs)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hp.le
    · have hw := mixed_product hd h hε.le he
      rw [Nat.cast_one,mul_one] at hw
      have hd' : (Fintype.card T : ℝ) ≤ 4 := by exact_mod_cast
        (show Fintype.card T ≤ 4 by omega)
      have hr : rateFor b ≤ mixedRate/16 :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [div_le_iff₀ hp]
      exact (mul_le_mul hr (pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2) (by positivity)
        (by have := mixedRate_pos; positivity)).trans (by linarith)
  · have hm : 1 ≤ (M : ℝ) := by exact_mod_cast (query_counts hd h he).1
    have hq' := hq T hd c h he
    rw [Nat.cast_add,Nat.cast_one] at hq'
    have ht := Real.sqrt_le_sqrt (le_of_not_ge hs)
    have hr : rateFor b ≤ b * Real.sqrt (threshold 28) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [div_le_iff₀ hp]
    refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
    have he' := mul_le_mul (show b * (Fintype.card T : ℝ)^2 ≤ 2*M by linarith)
      ht (Real.sqrt_nonneg _) (by positivity)
    linarith

/-- Both costs are attained. The lower estimate is for Qone minus the
single B call, and the upper estimate includes that call. -/
theorem uniform :
    ∃ b : ℝ, 0 < b ∧ ∀ (T : Register) [Nonempty T], 2 ≤ Fintype.card T →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
        ∃ m n : ℕ, Qone T ε = ((m+1 : ℕ) : ℕ∞) ∧ D T ε = (n : ℕ∞) ∧
          b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (m : ℝ) ∧
          b * (Fintype.card T : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) ∧
          (m : ℝ) + 1 ≤ (Real.pi+2) * (Fintype.card T : ℝ)^2 / Real.sqrt ε ∧
          (n : ℝ) ≤ (Real.pi+2) * (Fintype.card T : ℝ)^2 / Real.sqrt ε := by
  obtain ⟨b,hb,hl⟩ := circuit
  refine ⟨b,hb,?_⟩
  intro T inst hd ε hε he
  obtain ⟨⟨q,hq,hq'⟩,⟨r,hr,hr'⟩⟩ := Upper.uniform hd hε he
  obtain ⟨m',⟨m,hm,c,hc⟩,hM⟩ := minimumCost_attained (P := OneFeasible T ε) ⟨q,hq⟩
  obtain ⟨n,⟨d,hd'⟩,hN⟩ := minimumCost_attained
    (P := DilationFeasible T (T.tensor T) (canonical T) ε) ⟨r,hr⟩
  subst m'
  have hmq : ((m+1 : ℕ) : ℕ∞) ≤ q := hM ▸ minimumCost_le hq
  have hnr : (n : ℕ∞) ≤ r := hN ▸ minimumCost_le hr
  refine ⟨m,n,hM,hN,hl T hd c hc hε he,?_,?_,?_⟩
  · exact hl T hd _ (hd'.toSwitch (basisVector (T := T) (Classical.arbitrary T))) hε he
  · refine le_trans ?_ hq'
    exact_mod_cast ENat.natCast_le_natCast.mp hmq
  · exact (Nat.cast_le.mpr (ENat.natCast_le_natCast.mp hnr)).trans hr'

end QuantumSwitch.Accuracy.OneQuery
