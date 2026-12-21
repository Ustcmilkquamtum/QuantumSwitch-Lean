import Accuracy.Optimal.Precision.Tilt

/-!
# The private potential before and after a submission
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared Gaussian Moments
open scoped MatrixOrder ComplexOrder Kronecker

set_option maxHeartbeats 600000
variable {R : ℕ} {η : ℝ}

namespace Tilt

variable (T : Tilt k K) (D : Bank k K)

theorem origin_cell (R : ℕ) (ha : 0 ≤ η) (i : Key K) :
    T.atCell R η i (Pool.empty k) ≤
      Real.exp (6 * η * R) • (1 : CMatrix (cellSpace R i (Pool.empty k))) := by
  unfold atCell cell
  split
  · have h := Iso.back_mono ((Pool.empty k).carrier R (shrinks i)).put
      (liveValue_empty R ((Pool.empty k).active_proj (shrinks i)) (T.unit i) ha)
    refine h.trans_eq ?_
    erw [Iso.back,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Carrier.iso]
    rfl
  · have ht : 1 ≤ Real.exp (6 * η * R) := Real.one_le_exp (by positivity)
    simpa only [one_smul] using! smul_le_smul_of_nonneg_right ht
      (zero_le_one (α := CMatrix (cellSpace R i (Pool.empty k))))

theorem start_le (hr : 0 < R) (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    T.value (Bank.origin k K) R η ≤
      Real.exp (Fintype.card (Key K) * (6 * η * R)) • (1 : CMatrix ((Bank.origin k K).bundle R)) := by
  have h := (Bank.origin k K).potential_upper
    (V := T.atCell R η) (fun i => zero_le_one.trans (T.lower_cell hr ha hb i _))
    (fun _ => Real.exp (6*η*R)) (T.origin_cell R ha)
  simpa only [value,Finset.prod_const,Finset.card_univ,Real.exp_nat_mul] using h

theorem start_entry (hr : 0 < R) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (d : (Bank.origin k K).bundle R) :
    (T.value (Bank.origin k K) R η d d).re ≤
      Real.exp (Fintype.card (Key K) * (6 * η * R)) := by
  have h := (Matrix.le_iff.mp (T.start_le hr ha hb)).diag_nonneg (i := d)
  have hh := (Complex.le_def.mp h).1
  simpa only [Matrix.sub_apply,Matrix.smul_apply,Complex.sub_re,Matrix.one_apply_eq,
    Complex.real_smul,mul_one,Complex.ofReal_re,Complex.zero_re,sub_nonneg] using hh

variable [NeZero k]

theorem submit_exact (hr : 0 < R) (i : Key K) (h : T.use i = false) (η : ℝ) :
    ∑ o : D.Outcome R i, Iso.back (D.submit i o) (T.value (D.change i o) R η) =
      (D i).active (shrinks i) ⊗ₖ T.value D R η := by
  refine D.submit_eq i (T.atCell R η) _ ?_
  simp only [T.atCell_unused _ _ h,Iso.back]
  refine Eq.trans ?_ ((D i).submit_complete hr (shrinks i))
  refine Finset.sum_congr rfl fun o _ => ?_
  erw [Matrix.mul_one]

theorem submit_tilted (hr : k ≤ R) (ha : 0 ≤ η) (hb : η ≤ 1/4)
    (i : Key K) (h : T.use i) :
    ∑ o : D.Outcome R i, Iso.back (D.submit i o) (T.value (D.change i o) R η) ≤
      ((D i).alive.Q * damp (T.w i) η * (D i).alive.Q) ⊗ₖ T.value D R η := by
  have hR := (NeZero.pos k).trans_le hr
  have hp := D.submit_le i (T.atCell R η)
    ((D i).alive.Q * damp (T.w i) η * (D i).alive.Q) (fun _ => 1)
    (fun j => zero_le_one.trans (T.lower_cell hR ha hb j _))
  simp only [one_smul] at hp
  apply hp
  have hs (b : Bool) (he : b = true) :
      ∑ o : D.Outcome R i, Iso.back ((D i).submit b o) (T.cell R η i b ((D i).next o)) ≤
        ((D i).alive.Q * damp (T.w i) η * (D i).alive.Q) ⊗ₖ T.cell R η i b (D i) := by
    subst b
    simp only [T.cell_on i _ h]
    exact (D i).submit_value hr (T.unit i) ha hb
  exact hs _ (T.active i h)

end Tilt

end QuantumSwitch.Accuracy.Optimal.Precision
