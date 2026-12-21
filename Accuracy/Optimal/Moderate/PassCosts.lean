import Accuracy.Optimal.Moderate.PassData

/-! # The averaged price of centering and changing a copy -/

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


def correctionTotal (D : Fin n → Geometry k) (v : State C) :=
  ∑ i, sumCorrection (R.passList C D 0 i) (R.passList C D 1 i) ((R.endScan C D).assembled i v)

def doubleTotal (D : Fin n → Geometry k) (v : State C) :=
  ∑ i, sumDouble (R.passList C D 0 i) (R.passList C D 1 i) ((R.endScan C D).assembled i v)

def charge (n g : ℕ) (w z : ℝ) :=
  centerCost k n (R.cap 0) (R.cap 1) g w (Real.exp (-(k:ℝ)) * w) (Real.exp (-(k:ℝ)) * w) z

def extraCharge (n : ℕ) (w : ℝ) :=
  n * lineCost k n (R.cap 0) w (Real.exp (-(k:ℝ)) * w)

theorem cap_pos (d : Bit) : 0 < R.cap d := Flow.limit_pos (R.height_ge d)

theorem paid_x (D : Fin n → Geometry k) (t : Fin n) (v : State C)
    (d : Bit) (hv : weight v ≤ w) :
    ∑ i, xLoss (R.passList C D d i) (R.cap d) ((R.endScan C D).assembled i v) ≤
      Real.exp (-(k:ℝ)) * w :=
  (R.x_bound le_rfl d t (R.passList C D d) (fun _ => le_rfl) v).trans
    (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)

variable {R}

theorem PassData.total (hv : R.PassData D g h v w z) : (R.endScan C D).total v ≤ w :=
  (Ensemble.run_total (R.instrument n) C D le_rfl v).le.trans hv.mass

theorem PassData.charged (hv : R.PassData D g h v w z) (t : Fin n) (hg : 0 < g) :
    R.correctionTotal D v ≤ R.charge n g w z := by
  let E := R.endScan C D
  unfold correctionTotal
  refine (Finset.sum_le_sum (fun i _ => corrections
    (R.sites_disjoint (D := D) (C := C) le_rfl .pass .pass i)
    (R.cap_pos 0) (R.cap_pos 1) hg (E.assembled i v))).trans ?_
  rw [centerCost_sum,Ensemble.assembled_total]
  exact centerCost_mono hv.total (R.paid_x D t v 0 hv.mass) (R.paid_x D t v 1 hv.mass) hv.y

theorem PassData.doubled (hv : R.PassData D g h v w z) (t : Fin n) :
    R.doubleTotal D v ≤ R.extraCharge n w := by
  let E := R.endScan C D
  unfold doubleTotal
  refine (Finset.sum_le_sum (fun i _ => double_correction (R.passList C D 0 i)
    (R.passList C D 1 i) (R.cap_pos 0) (E.assembled i v))).trans ?_
  rw [← Finset.mul_sum,lineCost_sum,Ensemble.assembled_total]
  exact mul_le_mul_of_nonneg_left (lineCost_mono hv.total (R.paid_x D t v 0 hv.mass))
    (by positivity)

def fullCharge (k n g h : ℕ) (w z : ℝ) :=
  scoreCost k n g (((k : ℝ)^2 + h) / (k : ℝ)^2) w z z

theorem PassData.full (hv : R.PassData D g h v w z) (hh : 0 < h) (hg : 0 < g) :
    (R.endScan C D).score (R.passList C D 0) (R.passList C D 1) v ≤
      fullCharge k n g h w z := by
  let E := R.endScan C D
  unfold Ensemble.score
  refine (Finset.sum_le_sum (fun i _ => supported_cost
    (R.sites_disjoint (D := D) (C := C) le_rfl .pass .pass i)
    hh hg (supported_full h _ _ (E.assembled i v)))).trans ?_
  rw [scoreCost_sum,Ensemble.assembled_total]
  exact scoreCost_mono (by positivity) hv.total hv.y hv.xy

end Thresholds

end QuantumSwitch.Accuracy.Optimal.Moderate
