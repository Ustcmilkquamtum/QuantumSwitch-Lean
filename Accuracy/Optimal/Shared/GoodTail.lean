import Accuracy.Optimal.Shared.Good.Change
import Accuracy.Optimal.Shared.TapeCut

/-! # Simultaneous control of every selected set of Bell tests after one changed call

The private directional estimate holds on the entire space of raw records.
It therefore bounds the same first-row sectors after any one call has been
replaced. Enlarging these sectors by one cell absorbs a further tape action.
-/

open Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Lower Lower.Frame Moments TapeLayout Good

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem good_tail : Precision.GoodTail := by
  intro H hH
  let B := 4*H
  have hb : 4 ≤ B := by unfold B; linarith
  have hb' : 0 < B := by linarith
  let θ := 1 / (2*B)
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : Real.exp θ - 1 ≤ 1/B :=
    (half_tilt ht ht').trans_eq (by unfold θ; field_simp)
  have he' : Real.exp θ - 1 ≤ 1/4 :=
    he.trans (one_div_le_one_div_of_le (by norm_num) hb)
  let D := 32 / θ^2
  let A := D + 3
  have hd : 0 < D := by unfold D; positivity
  have ha : 1 ≤ A := by unfold A; linarith
  refine ⟨A,ha,1,?_⟩
  intro k K q R inst inst' hk hl hR S C a isA b hside
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl' : 1 ≤ load q k := (Real.one_le_sqrt.mpr hk').trans hl
  obtain ⟨h,hh,hs,hθ⟩ := cutoff_size ht (rfl : D = _) hl' k
  obtain ⟨F⟩ := rowRule_exists (Fin k) q
  refine ⟨Good.cut k q (h-1) b,Good.cut k q ((h-1)+1) b,
    good_tape b (h-1) (by
      rw [Nat.cast_add,Nat.cast_one]
      apply le_trans _ hs
      linarith only [hk']),?_⟩
  have hm : Fintype.card (Precision.Key K) * (6*(Real.exp θ-1)*R) ≤
      B*k*load q k*(Real.exp θ-1) := by
    have hx : 0 ≤ Real.exp θ - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht.le)
    rw [show (Fintype.card (Precision.Key K) : ℝ) * (6*(Real.exp θ-1)*R) =
      Fintype.card (Precision.Key K) * (6*(R:ℝ)) * (Real.exp θ-1) by ring]
    exact mul_le_mul_of_nonneg_right (hR.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show H ≤ B by unfold B; linarith) (by positivity)) (by positivity))) hx
  have hw := image_cut S (Precision.Setting.select q a) isA b hside F hh ht.le he'
    (Real.exp_le_exp.mpr hm)
  refine one_change S C a isA _ (cut_proj _ _) (Real.exp_pos (-(k*load q k))).le ?_
    (hw.trans (smul_le_smul_of_nonneg_right
      (cutoff_error (by linarith : 1 ≤ B) hl' ht ht' he hθ) zero_le_one))
  exact (Real.exp_le_exp.mpr (neg_le_neg (div_le_self (by positivity) ha))).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le ha)

end QuantumSwitch.Accuracy.Optimal.Shared
