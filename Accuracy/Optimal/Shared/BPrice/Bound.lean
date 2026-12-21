import Accuracy.Optimal.Shared.BPrice.Split
import Accuracy.Optimal.Shared.BPrice.Rates

/-! # Local Bell estimate for a block vector from the input cut -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))
  (F : Frames k K) (n : (S.staged C a).tapes.mid s) (b : Bit)

theorem local_grid : LocalGrid S C a e s F := by
  intro f hf
  rw [joint_test S C a e s F f hf,Setting.panel_B,Setting.panel_B]
  have h (n : (S.staged C a).tapes.mid s) :
      grid (J S C a e s F n) f ≤ 2 / (k:ℝ) *
        ((∑ j, testLine (Xline S C a e s F n) (fun y => f (y,j))) +
          ∑ y, testLine (Yline S C a e s F n) (fun j => f (y,j))) :=
    joint_bound _ _ _ (Q_proj S C a s n) (Q_large S C a s n)
      (U_nonneg S C a e s F n) (V_nonneg S C a e s F n) f
  apply (Finset.sum_le_sum (fun n _ => h n)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← X_test S C a e s F _ (fun y => hf (y,j))]
    exact S.grpLine_le C a e s false 0 _
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Y_test S C a e s F _ (fun j => hf (y,j))]
    exact S.grpLine_le C a e s false 1 _

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
