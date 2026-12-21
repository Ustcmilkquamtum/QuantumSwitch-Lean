import Accuracy.Optimal.Moderate.PassCosts

/-! # Polarization on the actual surviving histories -/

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


theorem pass_positive (P : Placing k n) (t : Fin n) (X Y : Finset (Fin n)) (u v : State C) :
    let T := R.trial P t
    let E := R.endScan C P.D
    E.portion (R.pick n .pass) (reversed X Y) u ≤
      2 * (debit k * (T.sink X Y u v).re) +
      E.score (R.passList C P.D 0) (R.passList C P.D 1) (u-v) +
      debit k * (R.correctionTotal P.D u + R.correctionTotal P.D v) +
      (debit k)^2 * R.doubleTotal P.D (u-v) := by
  intro T E
  have hx : debit k * (T.sink X Y u v).re =
      ∑ i, (crossAt (reversed X Y) (R.passList C P.D 0 i) (R.passList C P.D 1 i)
        (E.assembled i u) (E.assembled i v)).re := by
    have he := congrArg Complex.re (T.sink_cross X Y u v)
    simp only [Complex.re_ofReal_mul,Complex.re_sum] at he
    exact he
  rw [hx,Ensemble.portion,Ensemble.score,correctionTotal,correctionTotal,doubleTotal]
  dsimp only [E]
  simp only [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [R.assembled_sub]
  exact center_to_positive (reversed X Y) (R.sites_disjoint le_rfl .pass .pass i)
    (E.assembled i u) (E.assembled i v)

def adjustment (n g h : ℕ) (w a z : ℝ) :=
  fullCharge k n g h a (4*z) +
  debit k * (R.charge n g w z + R.charge n g w z) +
  (debit k)^2 * R.extraCharge n a

theorem pass_estimate (P : Placing k n) (t : Fin n) (X Y : Finset (Fin n))
    (hh : 0 < h) (hg : 0 < g) (hu : R.PassData P.D g h u w z)
    (hv : R.PassData P.D g h v w z) (hw : weight (u-v) ≤ a) :
    (R.endScan C P.D).portion (R.pick n .pass) (reversed X Y) u ≤
      2 * (debit k * ((R.trial P t).sink X Y u v).re) + R.adjustment n g h w a z := by
  have hd := hu.sub hv hw
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add (hu.charged t hg) (hv.charged t hg))
    (debit_nonneg k)
  have h₂ := mul_le_mul_of_nonneg_left (hd.doubled t) (sq_nonneg (debit k))
  refine (R.pass_positive P t X Y u v).trans ?_
  unfold adjustment
  rw [← add_assoc,← add_assoc]
  exact add_le_add (add_le_add (add_le_add le_rfl (hd.full hh hg)) h₁) h₂

end Thresholds

end QuantumSwitch.Accuracy.Optimal.Moderate
