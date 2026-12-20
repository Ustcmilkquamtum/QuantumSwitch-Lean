import Accuracy.Lower.Past.Domination
import Accuracy.Lower.Past.Causality

/-!
# The first successful Bell projection on every retained pattern
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse (Wave first)
open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)

variable {k n r m : ℕ} {G : Type} [Fintype G] (A B : Positions n)

def firstTerm (v : Wave n (Fin k) G) : ℝ :=
  ∑ s ∈ A, ∑ i ∈ B.filter (· < s), weight (Reverse.Q s i (Reverse.R i (first A Reverse.P v s)))

def price (m : ℕ) (ω : Pattern n) (s : Fin n) (v : Wave n (Fin k) G) : ℝ :=
  ∑ z : Back k G s, weight (observer A (through s ω) k m (front z v))

theorem price_nonneg (m : ℕ) (ω : Pattern n) (s : Fin n) (v : Wave n (Fin k) G) :
    0 ≤ price A m ω s v := Finset.sum_nonneg fun _ _ => weight_nonneg _

theorem charge_pattern (C : Protocol k n) (m : ℕ) (v : Rare.Vector C) :
    weight (charged C A m v) =
      ∑ ω : Pattern n, ∑ s : Fin n, price A m ω s (wave C ω v) := by
  rw [charged,gather_weight]
  simp_rw [slice_regroup C _ (fun φ u => weight (observer A φ k m u))]
  rw [Finset.sum_comm]
  rfl

variable [NeZero k] (ω : Pattern n)

theorem first_time (hm : m ≤ k^2) (hω : count ω ≤ m) (s : Fin n)
    (hs : s ∈ positions A replace ω) (v : Wave n (Fin k) G) :
    (∑ i ∈ (positions Aᶜ replace ω).filter (· < s),
      weight (Reverse.Q s i (Reverse.R i (first (positions A replace ω) Reverse.P v s)))) ≤
      4 * price A m ω s v := by
  have hb : (earlier A (through s ω)).card ≤ m := by
    rw [through_earlier]
    exact (Finset.card_filter_le _ _).trans ((marked_count Aᶜ ω).trans hω)
  have hv : Valid A (through s ω) m := ⟨(through_mem A ω s s le_rfl).mpr hs,hb⟩
  rw [← through_earlier A ω s]
  simp only [price,observer,ite_eq_left hv,LinearMap.comp_apply,← through_hit A ω s]
  exact clip_dominates s _ _ (earlier_lt _ _) (hb.trans hm)

theorem first_retained (hm : m ≤ k^2) (v : Wave n (Fin k) G) :
    (if count ω ≤ m then firstTerm (positions A replace ω) (positions Aᶜ replace ω) v else 0) ≤
    4 * ∑ s, price A m ω s v := by
  split
  · rename_i hω
    rw [firstTerm,Finset.mul_sum]
    exact (Finset.sum_le_sum (fun s hs => first_time A ω hm hω s hs v)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => mul_nonneg (by norm_num) (price_nonneg _ _ _ _ _)))
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => price_nonneg _ _ _ _ _)

theorem first_all (E : Experiment k r n) (C : Protocol k n) (b : Bit)
    {ε : ℝ} (h : Simulates C E.D ε) (hε : 0 ≤ ε) (he : ε ≤ E.P.p^4) (hm : m ≤ k^2) :
    (∑ ψ : Pattern n, if count ψ ≤ m then
      firstTerm (positions A replace ψ) (positions Aᶜ replace ψ) (wave C ψ (E.output C b))
        else 0) ≤
      4 * (136 * Real.sqrt ε + ((m:ℝ)/(k:ℝ)^2) * weight (E.output C b)) := by
  have hh := total_charge E C A b h hε he hm
  rw [charge_pattern] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun ψ _ => first_retained A ψ hm _

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
