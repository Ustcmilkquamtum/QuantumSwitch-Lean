import Accuracy.Optimal.Precision.InputPrices
import Accuracy.Optimal.Precision.PanelPositive
import Accuracy.Optimal.Precision.ManySquares

/-! # The scalar on a B mark as a bounded operator on the entire final memory -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript PhysicalPlan

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Precision.Circuit k K (2*q)) (a : Tag K)
  (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem earlier_charge (f : Fin q → Option (Tag K)) (t : ℕ)
    (i : Fin (q+1)) (j : (S.opened f i).epoch.hist) :
    (S.earlier f t i j).charge R q q := by
  induction i using Fin.induction with
  | zero => exact (S.opened f 0).allowed (by simp) (by simp) _
  | succ i ih =>
    change (if t ≤ atB i then
      (if t ≤ atA i then S.earlier f t i.castSucc j.1.2.1.2
        else (S.openedMid f i).epoch.bank j.1.2)
      else (S.opened f i.succ).epoch.bank j).charge R q q
    split
    · split
      · exact ih _
      exact (S.openedMid f i).allowed i.isLt i.isLt.le _
    exact (S.opened f i.succ).allowed i.isLt i.isLt _

def coeffB (n : (S.staged C a).tapes.End) : ℂ :=
  3 * traceRatio (((S.remembered C a) s).live (Fin.last q) n).By

theorem coeffB_le (n : (S.staged C a).tapes.End) : ‖coeffB S C a s n‖ ≤ 12 := by
  have ht := S.trace _ (earlier_charge S (Setting.select q a) (atB s) (Fin.last q) n.1)
  rw [coeffB,norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (LocalBound.trace_ratio ht)
    (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)

def price (s : Fin q) : CMatrix (S.Evidence C a) :=
  Matrix.diagonal fun u => coeffB S C a s ((S.staged C a).terminal u).2.2

theorem price_bound : Bound 144 (price S C a s) := by
  intro v
  rw [weight,weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [price,Matrix.mulVec_diagonal,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _)
    (coeffB_le S C a s _) 2).trans (by norm_num)) (sq_nonneg _)

theorem marked :
    S.markB C a c e s l m Z =
      price S C a s * S.piece C a false s c e (columnUnit l) (columnUnit m) Z := by
  have hh (n : (S.staged C a).tapes.End) :
      bProbe (((S.remembered C a) s).live (Fin.last q) n).By c e l m =
        coeffB S C a s n • stripCell c e (columnUnit l) (columnUnit m) := by
    ext (x|x) (y|y) <;> simp [coeffB,stripCell,bProbe,Precision.expose]
  rw [Setting.piece,Setting.tile,Setting.boardB,(S.staged C a).right_shown]
  change attach C (S.campaign a) ((S.staged C a).rightTape fun n =>
    atSite s (bProbe (((S.remembered C a) s).live (Fin.last q) n).By c e l m)) Z = _
  rw [(S.staged C a).right_shown]
  ext u v
  simp only [hh,SiteOp.scalar,price,Matrix.diagonal_mul,showControl,Iso.perm,Matrix.of_apply,
    control_entry,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  split <;> ring

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
