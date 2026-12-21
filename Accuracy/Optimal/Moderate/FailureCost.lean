import Accuracy.Optimal.Moderate.ProjectionScore

/-!
# Cost of all histories with a failed endpoint

The instrument can run past the stage-one count threshold. The excess
histories are charged with the unrestricted quadratic bound, using the
binomial tail of their total number of eligible stage-one sites.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

namespace Thresholds

variable {k n : ℕ} [NeZero k] (R : Thresholds k)

def Enough (n b : ℕ) (r : ℝ) : Prop :=
  (n : ℝ) ≤ r * R.first ∧ (b : ℝ) ≤ r * R.second

variable {C : Protocol k n} {D : Fin n → Geometry k} {b h g m : ℕ} {r : ℝ}

theorem rank_le (hb : R.Enough n b r) (hm : m ≤ n) (d : Bit)
    (i : (R.scan C D m).Index) (hc : ((R.scan C D m).eligible 1 i).card ≤ b) :
    ((1 - (choose d ((R.scan C D m).state i)).Q).rank : ℝ) ≤ r := by
  have ht : 0 < (R.threshold d : ℝ) :=
    by exact_mod_cast (NeZero.pos k).trans_le (R.threshold_ge d)
  apply le_of_mul_le_mul_right _ ht
  have he := R.history_rank C D d hm i
  have hs : ((1 - (choose d ((R.scan C D m).state i)).Q).rank : ℝ) *
      R.threshold d ≤ ((R.scan C D m).eligible d i).card := by exact_mod_cast he
  refine hs.trans ?_
  fin_cases d
  · exact (Nat.cast_le.mpr (show ((R.scan C D m).eligible 0 i).card ≤ n by
      simpa using Finset.card_le_univ ((R.scan C D m).eligible 0 i))).trans hb.1
  · exact (Nat.cast_le.mpr hc).trans hb.2

def width (k h : ℕ) (r : ℝ) := ((k : ℝ) * r + h) / (k : ℝ)^2

theorem branch_loss (hb : R.Enough n b r) (hr : 0 ≤ r) (hm : m ≤ n)
    (hh : 0 < h) (hg : 0 < g) (p q : Selection) (hf : p = .fail ∨ q = .fail)
    (i : (R.scan C D m).Index) (v : State C) :
    let u := (R.scan C D m).assembled i v
    let I := R.sites p 0 i
    let J := R.sites q 1 i
    rectangle I J u ≤ scoreCost k n g (width k h r) (weight u)
      (yLoss J g u) (xyLoss I h u) + (n : ℝ)^2 *
        (if b ≤ ((R.scan C D m).eligible 1 i).card then weight u else 0) := by
  intro u I J
  have ha : 0 ≤ width k h r := by unfold width; positivity
  by_cases hc : b ≤ ((R.scan C D m).eligible 1 i).card
  · rw [ite_eq_left hc]
    exact (rectangle_crude I J u).trans (le_add_of_nonneg_left (score_nonneg ha I J h g u))
  rw [ite_eq_right hc,mul_zero,add_zero]
  have hz (d : Bit) : ((k : ℝ) * (1 - (choose d ((R.scan C D m).state i)).Q).rank + h) /
      (k : ℝ)^2 ≤ width k h r := by
    unfold width
    have := R.rank_le hb hm d i (le_of_not_ge hc)
    gcongr
  have hs (d : Bit) : projectedOn (1 - (choose d ((R.scan C D m).state i)).Q)
      (R.sites .fail d i) u := fun _ hi => (R.failed_holds C D d hm i v hi).site
  have hd := R.sites_disjoint hm p q i
  rcases hf with h | h'
  · subst p
    exact projected_cost hd hh hg (choose 0 _).proj.one_sub (hz 0) (.inl (hs 0))
  · subst q
    exact projected_cost hd hh hg (choose 1 _).proj.one_sub (hz 1) (.inr (hs 1))

variable [DecidableEq (Space C (Private k) (Fin k))]

theorem failed_score (hb : R.Enough n b r) (hr : 0 ≤ r) (hm : m ≤ n)
    (hh : 0 < h) (hg : 0 < g) (p q : Selection) (hf : p = .fail ∨ q = .fail)
    (v : State C) :
    let E := R.scan C D m
    E.score (R.sites p 0) (R.sites q 1) v ≤
      scoreCost k n g (width k h r) (E.total v)
        (E.moment 1 (some false) (g+1) v) (E.moment 0 (some true) (h+1) v) +
        (n : ℝ)^2 * E.moment 1 none b v := by
  intro E
  unfold Ensemble.score
  refine (Finset.sum_le_sum fun i _ => R.branch_loss hb hr hm hh hg p q hf i v).trans ?_
  rw [Finset.sum_add_distrib,scoreCost_sum,Ensemble.assembled_total,← Finset.mul_sum]
  refine add_le_add (scoreCost_mono (by unfold width; positivity) le_rfl ?_ ?_)
    (mul_le_mul_of_nonneg_left (E.assembled_count 1 b v) (sq_nonneg _))
  · exact E.assembled_y 1 (R.sites q 1) (R.sites_eligible hm q 1) g v
  · exact E.assembled_xy 0 (R.sites p 0) (R.sites_eligible hm p 0) h v

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
