import Accuracy.Optimal.Moderate.PaidCost
import Accuracy.Optimal.Moderate.SinkEq

/-! # First-row estimates on both projected copies and their difference -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator


open Shared
open scoped MatrixOrder ComplexOrder Kronecker

namespace Thresholds

variable {k n : ℕ} [NeZero k] (R : Thresholds k)
variable {C : Protocol k n} {D : Fin n → Geometry k} {g h : ℕ}
  {u v : State C} {a b w z : ℝ}


abbrev endScan (C : Protocol k n) (D : Fin n → Geometry k) := R.scan C D n

abbrev passList (C : Protocol k n) (D : Fin n → Geometry k) (d : Bit) :
    (R.endScan C D).Index → Finset (Fin n) :=
  R.sites .pass d

structure PassData (D : Fin n → Geometry k) (g h : ℕ) (v : State C) (w z : ℝ) : Prop where
  mass : weight v ≤ w
  y : ∑ i, yLoss (R.passList C D 1 i) g ((R.endScan C D).assembled i v) ≤ z
  xy : ∑ i, xyLoss (R.passList C D 0 i) h ((R.endScan C D).assembled i v) ≤ z

theorem assembled_sub (i : (R.endScan C D).Index) (u v : State C) :
    (R.endScan C D).assembled i (u-v) =
      (R.endScan C D).assembled i u - (R.endScan C D).assembled i v := by
  let E := R.endScan C D
  let L := (wire C _).toLinearMap.comp ((E.part i).comp (Flow.purify (R.instrument n) C D))
  exact map_sub L u v

theorem diff_weight {X : Type} [Fintype X] (x y : X → ℂ) :
    weight (x-y) ≤ 2 * (weight x + weight y) := by
  simpa [sub_eq_add_neg,weight] using weight_add_le x (-y)

variable {R}

theorem PassData.sub (hu : R.PassData D g h u w z) (hv : R.PassData D g h v w z)
    (hw : weight (u-v) ≤ a) :
    R.PassData D g h (u-v) a (4*z) := by
  constructor
  · exact hw
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add hu.y hv.y)
      (show 0 ≤ (2 : ℝ) by norm_num)).trans (le_of_eq (by ring)))
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [R.assembled_sub,yLoss,map_sub,sub_sub_sub_comm]
    exact diff_weight _ _
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add hu.xy hv.xy)
      (show 0 ≤ (2 : ℝ) by norm_num)).trans (le_of_eq (by ring)))
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [R.assembled_sub,xyLoss,map_sub,sub_sub_sub_comm]
    exact diff_weight _ _

variable (R) [DecidableEq (Space C (Private k) (Fin k))]

theorem physical_pass (P : Placing k n) {N : CMatrix (Visible k)} (hN : Bound 1 N) (c j : Bit)
    (hh : P.AdmissibleCap 0 h) (hg : P.AdmissibleCap 1 g)
    (hw : weight (outMap C (Private k) (Fin k) N (P.input C c j)) ≤ w) :
    R.PassData P.D g h (outMap C (Private k) (Fin k) N (P.input C c j)) w (Real.exp (-(k:ℝ))) := by
  let E := R.endScan C P.D
  exact ⟨hw,
    (E.assembled_y 1 _ (R.sites_eligible le_rfl .pass 1) g _).trans
      (P.sym_bound (R.instrument n) le_rfl hN c j 1 false hg),
    (E.assembled_xy 0 _ (R.sites_eligible le_rfl .pass 0) h _).trans
      (P.sym_bound (R.instrument n) le_rfl hN c j 0 true hh)⟩

end Thresholds

end QuantumSwitch.Accuracy.Optimal.Moderate
