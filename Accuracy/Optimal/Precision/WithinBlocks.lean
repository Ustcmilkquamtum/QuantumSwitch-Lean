import Accuracy.Optimal.Precision.OffBound

/-! # Total costs on the current block and on all reference tests -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem omitted_sum {q : ℕ} (hs : SlotScale q k) {N : ℝ} (hN : 1 ≤ N) :
    (∑ _ : Fin q, 2*N*(Finset.univ : Finset (Fin q)).card) ≤
      2*N*testUnit k q := by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (test_q hs) (by positivity))
  ring

theorem Segments.omitted {q : ℕ} (A : Segments q k) (hs : SlotScale q k)
    {N : ℝ} (hN : 1 ≤ N) (I : Fin k → Finset (Fin q)) :
    (∑ i, ∑ _ ∈ A.chunk i, 2*N*(I i).card) ≤ 2*N*testUnit k q := by
  have h (i) (_ : Fin q) : 2*N*(I i).card ≤ 2*N*q :=
    mul_le_mul_of_nonneg_left (slot_card _) (by positivity)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => h i t).trans ?_
  rw [A.constant_sum]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (test_q hs) (by positivity))
  ring

theorem Segments.insertion {q : ℕ} (A : Segments q k) (hs : SlotScale q k)
    {Y : ℝ} (hY : 1 ≤ Y) :
    (∑ i, Y*(A.chunk i).card*(k*load q k)*((k:ℝ)^2+(A.chunk i).card)) ≤
      2*Y*testUnit k q := by
  have hL := hs.pos_load
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (A.block_le i)
    (show 0 ≤ Y*(A.chunk i).card*(k*load q k) by positivity))).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum,A.total_size]
  refine (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (test_block hs) (zero_le_one.trans hY))).trans_eq (by ring)
  unfold listUnit
  ring

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p : Trial K) {V W : CMatrix (Tape k q)} {M N H Y : ℝ}
    (hc : c ≠ e) (h : S.Large) (hM : 1 ≤ M) (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (f : S.HasFront C a V M) (b : S.HasBack C a V N) (y : S.HasInsertion C a Y)

include hc h hM hN hY f b y

theorem ref_preV (hH : 1 ≤ H) (g : S.Sector C a false 1 H V W) :
    (∑ t, S.atRef C a t (fun i => S.preV C a F c e i (S.state C a F p) t)) ≤
      refPrice H M N Y * testUnit k q := by
  have ho := S.ref_off C a F c e p hc h f b hM hN hH g
  have hi := (y.ref p F c e hc).trans
    (le_trans (le_of_eq (mul_assoc _ _ _))
      (mul_le_mul_of_nonneg_left (test_y h.size) (zero_le_one.trans hY)))
  simp only [current_full]
  refine (Finset.sum_le_sum fun t _ => S.current_ref C a F c e p Finset.univ t hc f b).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add ho (omitted_sum h.size hN)) (by norm_num)) hi)
      (by norm_num)).trans_eq ?_
  unfold refPrice
  ring

theorem current_preV (A : Segments q k) :
    (∑ i, ∑ t ∈ A.chunk i, S.atX C a t
      (S.currentA C a F c e (S.state C a F p) (A.chunk i) t)) ≤
      partialPrice M N Y * testUnit k q := by
  have ho := S.chunk_x_off C a F c e p hc h f b hM hN A
  have hi := (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    y.block p F c e (A.chunk i) hc).trans (A.insertion h.size hY)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ =>
    S.current_x C a F c e p (A.chunk i) t hc f b).trans ?_
  have hm := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add ho (A.omitted h.size hN A.chunk))
      (by norm_num : (0:ℝ) ≤ 2)) hi) (by norm_num : (0:ℝ) ≤ 2)
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hm ⊢
  refine hm.trans_eq ?_
  unfold partialPrice
  ring

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
