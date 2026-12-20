import Accuracy.Lower.Rare.PatternPenalty
import Accuracy.Lower.Rare.PatternLoss

/-!
# Pointwise reduction to reversed physical pairs

For every retained pattern the coherent Gram comparison accounts for
the vacancy mass, the two reversed time directions, and the discarded
part of the environmental windows. Empty lists contribute zero.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT Finset
open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)
open QuantumSwitch.Paper.Lower.Pattern (tracks)

def spread (j r : ℕ) (τ : ℝ) := 8 * ((j:ℝ)/r + τ)
def reverseCost (η : Probability) (τ : ℝ) := 8 * τ⁻¹ * rate η ^ 2
def residualCost (n r : ℕ) (η : Probability) := 8 * (1 + (n:ℝ)/r)^2 * rate η ^ 2

theorem spread_nonneg {j r : ℕ} {τ : ℝ} (ht : 0 < τ) : 0 ≤ spread j r τ := by
  unfold spread
  positivity

theorem reverseCost_nonneg {η : Probability} {τ : ℝ} (ht : 0 < τ) :
    0 ≤ reverseCost η τ := by
  unfold reverseCost
  positivity

theorem residualCost_nonneg {n r : ℕ} {η : Probability} : 0 ≤ residualCost n r η := by
  unfold residualCost
  positivity

namespace Experiment

variable {k n r m j : ℕ} [NeZero k] [NeZero r] (G : Experiment k r n)
    (C : Protocol k n) (ω : Pattern n) {τ : ℝ}

theorem empty (b : Bit) (hη : 0 < G.N.η.p) (hm : count ω ≤ m)
    (h : positions G.D clean ω = ∅ ∨ positions G.Dᶜ clean ω = ∅) :
    portion C ω (G.extracted C m b) = 0 := by
  funext ⟨z,i,l⟩
  rw [G.per_pattern C ω b hη hm]
  rcases h with h'|h' <;> simp [h']

set_option maxHeartbeats 600000 in
theorem compare_pattern (hη : 0 < G.N.η.p) (m : ℕ) (hj : (j:ℝ)/r ≤ 1/2)
    (ht : 0 < τ) (ht' : τ ≤ 1) :
    (overlap (portion C ω (G.extracted C m 1)) (portion C ω (G.extracted C m 0))).re ≤
      spread j r τ * (weight (portion C ω (G.extracted C m 1)) +
        weight (portion C ω (G.extracted C m 0))) +
      reverseCost G.N.η τ * (G.reversedAt C 1 ω m + G.reversedAt C 0 ω m) +
      residualCost n r G.N.η * G.charge C ω j := by
  have hz : 0 ≤ spread j r τ * (weight (portion C ω (G.extracted C m 1)) +
        weight (portion C ω (G.extracted C m 0))) +
      reverseCost G.N.η τ * (G.reversedAt C 1 ω m + G.reversedAt C 0 ω m) +
      residualCost n r G.N.η * G.charge C ω j :=
    add_nonneg (add_nonneg (mul_nonneg (spread_nonneg ht)
      (add_nonneg (weight_nonneg _) (weight_nonneg _)))
      (mul_nonneg (reverseCost_nonneg ht)
        (add_nonneg (G.reversed_nonneg C 1 ω m) (G.reversed_nonneg C 0 ω m))))
      (mul_nonneg residualCost_nonneg (G.charge_nonneg C ω j))
  by_cases hm : count ω ≤ m
  · by_cases h : positions G.D clean ω = ∅ ∨ positions G.Dᶜ clean ω = ∅
    · refine le_trans (le_of_eq ?_) hz
      rw [G.empty C ω 1 hη hm h,Frame.overlap_zero_left,Complex.zero_re]
    obtain ⟨h1,h0⟩ := not_or.mp h
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h1))
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h0))
    have ha' : a ≤ n := by
      have hw := Finset.card_le_univ (positions G.D clean ω)
      rw [Fintype.card_fin,ha] at hw
      omega
    have hd' : d ≤ n := by
      have hw := Finset.card_le_univ (positions G.Dᶜ clean ω)
      rw [Fintype.card_fin,hd] at hw
      omega
    have he := (tracks _ _ (separated ω G.D) ha hd).coherent G.N.embedding (choices k)
      ha' hd' (k := j) (by simpa only [Fintype.card_fin] using hj) ht ht'
      (G.gap_support C ω 1 ha hd) (G.gap_support C ω 0 ha hd)
      (G.discarded_charge C ω j 1 ha hd) (G.discarded_charge C ω j 0 ha hd)
    rw [G.assembled C ω 1 hη hm ha hd,G.assembled C ω 0 hη hm ha hd,
      G.pattern_penalty C ω hm ha hd,Fintype.card_fin] at he
    exact (Complex.re_le_norm _).trans (he.trans_eq (by
      simp only [spread,reverseCost,residualCost,mul_assoc]))
  · refine le_trans (le_of_eq ?_) hz
    rw [G.discarded C ω 1 hm,Frame.overlap_zero_left,Complex.zero_re]

theorem compare (hη : 0 < G.N.η.p) (m : ℕ) (hj : (j:ℝ)/r ≤ 1/2)
    (ht : 0 < τ) (ht' : τ ≤ 1) :
    (overlap (G.extracted C m 1) (G.extracted C m 0)).re ≤
      spread j r τ * (weight (G.extracted C m 1) + weight (G.extracted C m 0)) +
      reverseCost G.N.η τ * (G.reversed C 1 m + G.reversed C 0 m) +
      residualCost n r G.N.η * ((n:ℝ)^2 * ∑ ω, G.losses C j ω) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun ω _ =>
    G.compare_pattern C ω hη m hj ht ht'
  rw [← Complex.re_sum,portion_overlap] at h
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,portion_weight,
    G.reversed_sum,G.charge_sum] using h

end Experiment
end QuantumSwitch.Accuracy.Lower.Rare
