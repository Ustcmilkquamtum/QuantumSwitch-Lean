import Accuracy.Lower.Rare.VacancyBound
import Accuracy.Lower.Rare.SwitchFlags

/-!
# The directed penalty on a pair of clean lists

At fixed labels a reversed pair has an exact replacement probability.
Summing the clean patterns uses the flag bijection separately at each
pair, preserving the activation cutoff.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Experiment

open QIT Matrix Finset
open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)
open QuantumSwitch.Paper.Lower.Pattern (tracks tracks_sum)

variable {k n r m a d : ℕ} [NeZero k] (G : Experiment k r n)
    (C : Protocol k n) (b : Bit) (ω : Pattern n)

def reversedAt (m : ℕ) : ℝ :=
  if count ω ≤ m then
    ∑ s ∈ positions (sites G.D b) clean ω, ∑ t ∈ positions (sites G.D b)ᶜ clean ω,
      if t < s then joint C s t (switched ω s t) (G.output C b) else 0
  else 0

def reversed (m : ℕ) : ℝ :=
  ∑ ω : Pattern n, if count ω ≤ m then
    ∑ s ∈ positions (sites G.D b) replace ω, ∑ t ∈ positions (sites G.D b)ᶜ replace ω,
      if t < s then joint C s t ω (G.output C b) else 0
  else 0

theorem reversed_nonneg (m : ℕ) : 0 ≤ G.reversedAt C b ω m := by
  unfold reversedAt
  split
  · refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => ?_
    split
    · exact weight_nonneg _
    exact le_rfl
  exact le_rfl

theorem reversed_sum (m : ℕ) : ∑ ω, G.reversedAt C b ω m = G.reversed C b m :=
  switch_sum (sites G.D b) (sites G.D b)ᶜ m
    (fun ω s t => if t < s then joint C s t ω (G.output C b) else 0)

theorem pattern_penalty (hm : count ω ≤ m)
    (ha : (positions G.D clean ω).card = a+1) (hd : (positions G.Dᶜ clean ω).card = d+1) :
    (tracks _ _ (separated ω G.D) ha hd).penalty (G.gaps C ω 1) (G.gaps C ω 0) =
      rate G.N.η ^ 2 * (G.reversedAt C 1 ω m + G.reversedAt C 0 ω m) := by
  rw [Paper.Lower.Coherent.Lists.penalty,tracks_sum _ _ (separated ω G.D) ha hd
    (fun s t => (if s < t then weight (G.gaps C ω 1 s t) else 0) +
      (if t < s then weight (G.gaps C ω 0 s t) else 0))]
  simp only [reversedAt,hm,ite_true,sites,one_ne_zero,ite_false,compl_compl,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
    split
    · rename_i h
      rw [G.gap_one C ω h.ne]
      simp only [switched,Paper.Lower.Pattern.pair_swap h.ne]
    exact (mul_zero _).symm
  · refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
    split
    · rename_i h
      exact G.gap_zero C ω h.ne.symm
    exact (mul_zero _).symm

end QuantumSwitch.Accuracy.Lower.Rare.Experiment
