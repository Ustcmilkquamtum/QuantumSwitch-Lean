import Accuracy.Optimal.Precision.WithinBlocks
import Accuracy.Optimal.Precision.CommonBills

/-! # Earlier complete blocks, extended up to the common final time -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p : Trial K) {V : CMatrix (Tape k q)} {N U L : ℝ}
    (hc : c ≠ e) (h : S.Large) (hN : 1 ≤ N) (hU : 1 ≤ U) (hL : 1 ≤ L)
    (b : S.HasBack C a V N) (u : S.HasRows C a U) (d : S.LinkRows C a L)

include hc h hU hL u d

omit hL in
theorem completed_x (I : Finset (Fin q)) (A : Segments q k) (i : Fin k) :
    CostsAtMost (fun z => ∑ t ∈ A.chunk i, S.atX C a t
      (S.completedA C a (frames z) c e (S.state C a (frames z) p) I))
      (2*(blockSize k q * (U*(k:ℝ)^2*load q k^2) +
        blockSize k q * (L*(k:ℝ)^2*load q k^2))) := by
  let y (z : World k K) (l) := S.vRow C a p I c e l z
  let x (z : World k K) := S.completedA C a (frames z) c e (S.state C a (frames z) p) I
  have hy := (S.common_v C a c e p I (A.chunk i) u hc).mono
    (mul_le_mul_of_nonneg_right (A.block_le i) (by positivity))
  have hz := (d p I c e hc).mul (test_block_nn h.size)
  refine hy.merge hz (fun z => ?_) (by norm_num)
  have he : x z = fun l => y z l + (x z l-y z l) := by funext l; abel
  have hm := Finset.sum_le_sum (s := A.chunk i) fun t _ =>
    S.x_add C a t (y z) (fun l => x z l-y z l)
  rw [← he,← Finset.mul_sum,Finset.sum_add_distrib] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  exact (S.x_list C a (A.chunk i) (fun l => x z l-y z l)).trans
    (mul_le_mul_of_nonneg_right (A.block_le i) (Finset.sum_nonneg fun _ _ => weight_nonneg _))

include hN b

theorem prior_preV (A : Segments q k) :
    CostsAtMost (fun z => ∑ i, ∑ t ∈ A.chunk i, S.atX C a t
      (S.currentA C a (frames z) c e (S.state C a (frames z) p) (A.prior i) t))
      (completePrice U L N * testUnit k q) := by
  have hp := CostsAtMost.sum_const Finset.univ (fun i _ =>
    S.completed_x C a c e p hc h hU u d (A.prior i) A i)
  rw [Finset.card_univ,Fintype.card_fin] at hp
  have he := hp.mono (previous_rate h.size U L hU hL)
  have hj := CostsAtMost.uniform (fun _ : World k K => A.omitted h.size hN A.prior)
  rw [completePrice,mul_assoc (2:ℝ) _ (testUnit k q),add_mul]
  refine he.merge hj (fun z => ?_) (by norm_num)
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := A.chunk i) fun t ht =>
      S.previous_x C a (frames z) c e p (A.prior i) t hc b (A.before_le i t ht)
  refine hm.trans_eq ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
