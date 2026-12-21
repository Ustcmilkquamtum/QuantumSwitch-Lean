import Accuracy.Optimal.Moderate.FailureCost
import Accuracy.Optimal.Moderate.ArraySum
import Accuracy.Optimal.Moderate.Placing

/-!
# The physical array and the surviving tests

The estimates use the original comb vectors and are uniform in the
metric, answer frames, and choice of position rectangle.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

namespace Thresholds

variable {k n : ℕ} [NeZero k] (R : Thresholds k)

variable {C : Protocol k n} {D : Fin n → Geometry k} {b h g m : ℕ}
    {r : ℝ} {N : CMatrix (Visible k)}

theorem portion_split (D : Fin n → Geometry k) (F : Fin n → Fin n → Prop) [DecidableRel F]
    (v : State C) :
    let E := R.scan C D n
    E.portion (R.pick n .both) F v ≤ E.portion (R.pick n .pass) F v +
      E.score (R.sites .fail 0) (R.sites .both 1) v +
      E.score (R.sites .both 0) (R.sites .fail 1) v := by
  intro E
  simp only [Ensemble.portion,Ensemble.score,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change pairPortion F (R.sites .both 0 i) (R.sites .both 1 i) _ ≤ _
  rw [R.sites_union le_rfl 0 i,R.sites_union le_rfl 1 i]
  exact pairPortion_split _ _ _ _ _ _

def cost (k n g : ℕ) (a w : ℝ) :=
  scoreCost k n g a w (Real.exp (-(k : ℝ))) (Real.exp (-(k : ℝ)))

def failedCost (k n g h : ℕ) (r w : ℝ) :=
  cost k n g (width k h r) w + (n : ℝ)^2 * Real.exp (-(k : ℝ))

variable [DecidableEq (Space C (Private k) (Fin k))]

theorem physical_whole (P : Placing k n) (hN : Bound 1 N) (c j : Bit)
    (hh : 0 < h) (hg : 0 < g) (hh' : P.AdmissibleCap 0 h) (hg' : P.AdmissibleCap 1 g)
    (F : Fin n → Fin n → Prop) [DecidableRel F] (hF : ∀ t s, F t s → t ≠ s) :
    let v := outMap C (Private k) (Fin k) N (P.input C c j)
    Ensemble.array (R.instrument n) P.D F v ≤
      16 * cost k n g (((k : ℝ)^2 + h) / (k : ℝ)^2) (weight v) := by
  intro v
  let E := R.scan C P.D n
  let I := R.sites (C := C) (D := P.D) (m := n) .both 0
  let J := R.sites (C := C) (D := P.D) (m := n) .both 1
  have ha : 0 ≤ (((k : ℝ)^2 + h) / (k : ℝ)^2) := by positivity
  refine (Ensemble.compare_array (R.actual_tests n) _ F hF v).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (E.portion_le (R.pick n .both) F v).trans ?_
  refine (E.score_bound I J (R.sites_disjoint le_rfl .both .both)
    (R.sites_eligible le_rfl .both 0) (R.sites_eligible le_rfl .both 1)
    hh hg ha v (fun _ => supported_full _ _ _ _)).trans ?_
  exact scoreCost_mono ha (Ensemble.run_total (R.instrument n) C P.D le_rfl v).le
    (P.sym_bound (R.instrument n) le_rfl hN c j 1 false hg')
    (P.sym_bound (R.instrument n) le_rfl hN c j 0 true hh')

theorem physical_failed (P : Placing k n) (hN : Bound 1 N) (c j : Bit)
    (hh : 0 < h) (hg : 0 < g) (hh' : P.AdmissibleCap 0 h) (hg' : P.AdmissibleCap 1 g)
    (hb : R.Enough n b r) (hr : 0 ≤ r) (hb' : 4*k ≤ b)
    (hn : (n : ℝ) * rate P.p 1 ≤ b)
    (p q : Selection) (hf : p = .fail ∨ q = .fail) :
    let E := R.scan C P.D n
    let v := outMap C (Private k) (Fin k) N (P.input C c j)
    E.score (R.sites p 0) (R.sites q 1) v ≤ failedCost k n g h r (weight v) := by
  intro E v
  refine (R.failed_score (D := P.D) hb hr le_rfl hh hg p q hf v).trans ?_
  exact add_le_add (scoreCost_mono (by unfold width; positivity)
    (Ensemble.run_total (R.instrument n) C P.D le_rfl v).le
    (P.sym_bound (R.instrument n) le_rfl hN c j 1 false hg')
    (P.sym_bound (R.instrument n) le_rfl hN c j 0 true hh'))
    (mul_le_mul_of_nonneg_left (P.count_bound (R.instrument n) le_rfl hN c j 1 hb' hn)
      (sq_nonneg _))

theorem physical_surviving (P : Placing k n) (hN : Bound 1 N) (c j : Bit)
    (hh : 0 < h) (hg : 0 < g) (hh' : P.AdmissibleCap 0 h) (hg' : P.AdmissibleCap 1 g)
    (hb : R.Enough n b r) (hr : 0 ≤ r) (hb' : 4*k ≤ b)
    (hn : (n : ℝ) * rate P.p 1 ≤ b)
    (F : Fin n → Fin n → Prop) [DecidableRel F] (hF : ∀ t s, F t s → t ≠ s) :
    let E := R.scan C P.D n
    let v := outMap C (Private k) (Fin k) N (P.input C c j)
    Ensemble.array (R.instrument n) P.D F v ≤
      16 * (E.portion (R.pick n .pass) F v + 2 * failedCost k n g h r (weight v)) := by
  intro E v
  refine (Ensemble.compare_array (R.actual_tests n) _ F hF v).trans
    (mul_le_mul_of_nonneg_left ((R.portion_split P.D F v).trans ?_) (by norm_num))
  rw [two_mul,← add_assoc]
  exact add_le_add (add_le_add le_rfl
    (R.physical_failed P hN c j hh hg hh' hg' hb hr hb' hn .fail .both (.inl rfl)))
    (R.physical_failed P hN c j hh hg hh' hg' hb hr hb' hn .both .fail (.inr rfl))

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
