import Accuracy.Optimal.Precision.BAUnit
import Accuracy.Optimal.Precision.CutBills
import Accuracy.Optimal.Shared.OffRow

/-! # Distinct-position charges on the full schedule and disjoint blocks -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem Segments.front_sum {q : ℕ} (A : Segments q k) (f : Fin q → ℝ) (N : ℝ) :
    (∑ i, 4*((∑ s ∈ A.chunk i, f s)+2*q*(N*(A.chunk i).card/k))) =
      4*((∑ s, f s)+2*q*(N*q/k)) := by
  rw [← Finset.mul_sum,Finset.sum_add_distrib,A.total,← Finset.mul_sum,
    ← Finset.sum_div,← Finset.mul_sum,A.total_size]

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p : Trial K) {V W : CMatrix (Tape k q)} {M N H : ℝ} (hc : c ≠ e)
    (h : S.Large) (f : S.HasFront C a V M) (b : S.HasBack C a V N)

include h hc f b

theorem total_off :
    (∑ l, weight (S.fullOff C a F c e (S.state C a F p) Finset.univ l)) ≤
      offPrice M N * listUnit k q := by
  have he := S.fullOff_energy C a F c e p Finset.univ hc h f b
  rw [Finset.card_univ,Fintype.card_fin] at he
  rw [← total_off_eq h.size]
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (f.cost p F c e hc) le_rfl)
    (by norm_num))

theorem chunks_off (A : Segments q k) :
    (∑ i, ∑ l, weight (S.fullOff C a F c e (S.state C a F p) (A.chunk i) l)) ≤
      offPrice M N * listUnit k q := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    S.fullOff_energy C a F c e p (A.chunk i) hc h f b
  rw [A.front_sum] at he
  rw [← total_off_eq h.size]
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (f.cost p F c e hc) le_rfl)
    (by norm_num))

theorem ref_off (hM : 1 ≤ M) (hN : 1 ≤ N) (hH : 1 ≤ H) (g : S.Sector C a false 1 H V W) :
    (∑ t, S.atRef C a t (S.fullOff C a F c e (S.state C a F p) Finset.univ)) ≤
      2*(H*offPrice M N+1)*testUnit k q := by
  have hL := h.size.pos_load
  have hb := S.ref_pair_budget C a h.size hH Finset.univ g (by decide : 4 ≤ 36)
    (S.fullOff_rare C a F c e p Finset.univ hc h f b)
  simp only [atRef,rPanel_B]
  refine hb.trans ?_
  have he := S.total_off C a F c e p hc h f b
  have hp : 0 ≤ offPrice M N := by unfold offPrice; positivity
  rw [mul_assoc (2:ℝ) _ (testUnit k q),add_mul,one_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (test_one h.size)) (by norm_num)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (test_y h.size) (by positivity))
  unfold listUnit
  ring

theorem chunk_x_off (hM : 1 ≤ M) (hN : 1 ≤ N) (A : Segments q k) :
    (∑ i, ∑ t ∈ A.chunk i, S.atX C a t
      (S.fullOff C a F c e (S.state C a F p) (A.chunk i))) ≤
      2*offPrice M N*testUnit k q := by
  have ho (i) := S.x_list C a (A.chunk i) (S.fullOff C a F c e (S.state C a F p) (A.chunk i))
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => (ho i).trans
    (mul_le_mul_of_nonneg_right (A.block_le i) (Finset.sum_nonneg fun _ _ => weight_nonneg _))
  rw [← Finset.mul_sum] at he
  refine (he.trans (mul_le_mul_of_nonneg_left (S.chunks_off C a F c e p hc h f b A)
    (test_block_nn h.size))).trans ?_
  rw [mul_left_comm, mul_comm (2:ℝ) _, mul_assoc]
  exact mul_le_mul_of_nonneg_left (test_block h.size) (by unfold offPrice; positivity)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
