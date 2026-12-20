import Accuracy.Blocks.Quiet

/-!
# Comparing the two basis populations

The difference is tested only on histories with no recorded decay.
An input-dependent initial instrument need not have a common success
probability on the two computational-basis inputs.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

variable {J : Type} [Fintype J] {W : J → Register} {m : J → ℕ}

theorem marginal {Z B : Type} [Fintype Z] [Fintype B] (N : Sheet Q Z Q B) :
    partialTraceB (visible N) = partialTraceB (hidden N) := by
  ext i j
  simp only [partialTraceB,visible,publicRows,Cut.hidden,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.of_apply]
  exact Finset.sum_comm

theorem pop_hidden (X : View Q Q W m) (i : Q) :
    pop X i = ∑ j : Quiet m, (partialTraceB (hidden (X j)) i i).re := by
  rw [pop_eq,rows_gram,← Complex.re_sum]
  simp only [← marginal]
  simp only [partialTraceB,Matrix.sum_apply]
  exact congrArg Complex.re Finset.sum_comm

def sign : CMatrix Q := (flag 0 + flag 0) - 1

theorem sign_test (M : CMatrix Q) :
    (M * sign).trace.re = (M 0 0).re - (M 1 1).re := by
  simp [sign,flag,Matrix.trace,Q,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg]

theorem compare_pop {Z : Type} [Fintype Z] [DecidableEq Z] (M : CMatrix (Q × Z)) :
    |(partialTraceB M 0 0).re - (partialTraceB M 1 1).re| ≤ traceNorm (decouple M) := by
  have hs : ‖sign‖ ≤ 1 := (flag_good (0 : Q)).symmetry
  have hw := dual_bound (partialTraceB (decouple M)) _ zero_lt_one hs
  rw [one_mul] at hw
  refine le_trans ?_ (hw.trans (traceNorm_partialTraceB_le_matrix _))
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [sign_test,decouple,partialTraceB_sub]
  have he (N : CMatrix Z) : partialTraceB (mixed Q ⊗ₖ N) 0 0 =
      partialTraceB (mixed Q ⊗ₖ N) 1 1 := by
    simp [partialTraceB,Score.mixed]
  simp only [Matrix.sub_apply,Complex.sub_re,he]
  rw [sub_sub_sub_cancel_right]

theorem pop_bound (X : View Q Q W m) :
    |pop X 0 - pop X 1| ≤ ∑ j, traceNorm (decouple (hidden (X j))) := by
  rw [pop_hidden,pop_hidden,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  exact (Finset.sum_le_sum (fun (j : Quiet m) _ => compare_pop (hidden (X j)))).trans
    (sub_le (fun j => decide (m j = 0)) (fun j => traceNorm (decouple (hidden (X j))))
      (fun _ => traceNorm_nonneg _))

end QuantumSwitch.Accuracy.Blocks
