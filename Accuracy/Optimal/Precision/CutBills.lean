import Accuracy.Optimal.Precision.CutTime
import Accuracy.Optimal.Precision.BlockBell

/-! # Positive tests at a cut, with the omitted term charged once -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem bill_plus {X : Type} [Fintype X] {L : Fin k → Fin k → CMatrix X}
    (h : ∀ v, 0 ≤ testLine L v) (v w : Fin k → X → ℂ) :
    testLine L (v+w) ≤ 2*(testLine L v + testLine L w) := by
  have he : testLine L (-w) = testLine L w := by
    simp [testLine,Matrix.mulVec_neg,overlap]
  simpa only [he,sub_neg_eq_add] using bill_double h v (-w)

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem x_add (v w : Pair k → S.Evidence C a → ℂ) :
    S.atX C a s (fun i => v i+w i) ≤ 2*(S.atX C a s v + S.atX C a s w) := by
  unfold atX testPair
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ =>
    bill_plus (S.Bline_nonneg C a s 0) (fun y => v (x,y)) (fun y => w (x,y))

theorem ref_add (v w : Pair k → S.Evidence C a → ℂ) :
    S.atRef C a s (fun i => v i+w i) ≤ 2*(S.atRef C a s v + S.atRef C a s w) := by
  unfold atRef testRef
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => testReal_add (S.refB_nonneg C a s) _ _

theorem x_list (I : Finset (Fin q)) (v : Pair k → S.Evidence C a → ℂ) :
    (∑ t ∈ I, S.atX C a t v) ≤ ((k:ℝ)^2+I.card) * ∑ i, weight (v i) := by
  unfold atX testPair
  rw [Finset.sum_comm,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => S.block_bell C a I _

variable (p : Trial K) (I : Finset (Fin q)) (t : Fin q)
    {V : CMatrix (Tape k q)} {M N : ℝ} (hc : c ≠ e)
    (f : S.HasFront C a V M) (b : S.HasBack C a V N)

include hc b

theorem omitted_x :
    S.atX C a t (S.backLast C a F c e (S.state C a F p) I t) ≤ 2*N*I.card := by
  rw [atX,panel_B]
  refine (S.panel_pair_small C a t false 0 _).trans ?_
  refine (mul_le_mul_of_nonneg_left (b.costLast p F c e hc I t) (by positivity)).trans_eq ?_
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  field_simp

theorem omitted_ref :
    S.atRef C a t (S.backLast C a F c e (S.state C a F p) I t) ≤ 2*N*I.card := by
  rw [atRef,rPanel_B]
  refine (S.ref_pair_small C a t false _).trans ?_
  refine (mul_le_mul_of_nonneg_left (b.costLast p F c e hc I t) (by positivity)).trans_eq ?_
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  field_simp

theorem previous_x (hi : I ⊆ Finset.Iic t) :
    S.atX C a t (S.currentA C a F c e (S.state C a F p) I t) ≤
      2*(S.atX C a t (S.completedA C a F c e (S.state C a F p) I) + 2*N*I.card) := by
  refine (Filtration.skip_pair (S.Bline_local C a F t 0) (S.Bline_nonneg C a t 0)
    (fun i => S.current_past C a F c e i p I t hc)
    (fun i => S.complete_future C a F c e i p I t hc b hi)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (S.omitted_x C a F c e p I t hc b))
    (by norm_num)

include f

theorem current_x :
    S.atX C a t (S.currentA C a F c e (S.state C a F p) I t) ≤
      2*(2*(S.atX C a t (S.fullOff C a F c e (S.state C a F p) I) + 2*N*I.card) +
        S.atX C a t (S.insertedA C a F c e (S.state C a F p) I t)) := by
  have hp := Filtration.skip_pair (S.Bline_local C a F t 0) (S.Bline_nonneg C a t 0)
    (fun i => S.off_past C a F c e i p I t hc f b)
    (fun i => S.off_future C a F c e i p I t hc f b)
  have ht := hp.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (S.omitted_x C a F c e p I t hc b)) (by norm_num))
  have he := S.x_add C a t (S.offA C a F c e (S.state C a F p) I t)
    (S.insertedA C a F c e (S.state C a F p) I t)
  simp only [← S.off_inserted C a F c e] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) (by norm_num))

theorem current_ref :
    S.atRef C a t (S.currentA C a F c e (S.state C a F p) I t) ≤
      2*(2*(S.atRef C a t (S.fullOff C a F c e (S.state C a F p) I) + 2*N*I.card) +
        S.atRef C a t (S.insertedA C a F c e (S.state C a F p) I t)) := by
  have hp (i) := Filtration.skip_ref (S.refB_local C a F t) (S.refB_nonneg C a t)
    (S.off_past C a F c e i p I t hc f b) (S.off_future C a F c e i p I t hc f b)
  have hv := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hv
  have ht := hv.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (S.omitted_ref C a F c e p I t hc b)) (by norm_num))
  have he := S.ref_add C a t (S.offA C a F c e (S.state C a F p) I t)
    (S.insertedA C a F c e (S.state C a F p) I t)
  simp only [← S.off_inserted C a F c e] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) (by norm_num))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
