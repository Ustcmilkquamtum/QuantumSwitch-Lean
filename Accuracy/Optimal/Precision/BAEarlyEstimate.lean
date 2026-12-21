import Accuracy.Optimal.Precision.CompletedBlocks

/-! # The early derivative inside the BA comparison -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem testPrice_pos {H U L M N Y : ℝ}
    (hH : 1 ≤ H) (hU : 1 ≤ U) (hL : 1 ≤ L) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hY : 1 ≤ Y) : 0 ≤ testPrice H U L M N Y := by
  unfold testPrice completePrice partialPrice refPrice offPrice
  positivity

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p : Trial K) {V W : CMatrix (Tape k q)} {D M N Y U L H : ℝ}
    (hc : c ≠ e) (h : S.Large) (hM : 1 ≤ M) (hN : 1 ≤ N) (hY : 1 ≤ Y)
    (hU : 1 ≤ U) (hL : 1 ≤ L) (hH : 1 ≤ H) (hD : 1 ≤ D)
    (f : S.HasFront C a V M) (b : S.HasBack C a V N) (y : S.HasInsertion C a Y)
    (u : S.HasRows C a U) (d : S.LinkRows C a L) (g : S.Sector C a false 1 H V W)
    (r : S.BLocal C a D)

theorem partition_x (A : Segments q k) :
    (∑ t, S.atX C a t (fun i => S.preV C a F c e i (S.state C a F p) t)) ≤
      2*((∑ i, ∑ t ∈ A.chunk i, S.atX C a t
          (S.currentA C a F c e (S.state C a F p) (A.prior i) t)) +
        (∑ i, ∑ t ∈ A.chunk i, S.atX C a t
          (S.currentA C a F c e (S.state C a F p) (A.chunk i) t))) := by
  rw [← A.total,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  obtain ⟨hd,he⟩ := A.split i t ht
  have eq (l) := S.current_pair C a F c e l (S.state C a F p) (A.prior i) t
    (A.before i t ht) hd he
  simp only [eq]
  exact S.x_add C a t _ _

include hc hM hN hY hU hL h f b y u d

theorem x_preV :
    CostsAtMost (fun z => ∑ t, S.atX C a t
      (fun i => S.preV C a (frames z) c e i (S.state C a (frames z) p) t))
      (2*(completePrice U L N + partialPrice M N Y)*testUnit k q) := by
  obtain ⟨A⟩ := segments h.size
  have hx := S.prior_preV C a c e p hc h hN hU hL b u d A
  have hy := CostsAtMost.uniform (fun z : World k K =>
    S.current_preV C a (frames z) c e p hc h hM hN hY f b y A)
  rw [mul_assoc,add_mul]
  exact hx.merge hy (fun z => S.partition_x C a (frames z) c e p A) (by norm_num)

include hH hD g r in
theorem earlyA_cost :
    CostsAtMost (fun z => weight (∑ t, S.earlyA C a (frames z) c e
      (S.state C a (frames z) p) t)) ((D*testPrice H U L M N Y)*scale k q) := by
  have hx := S.x_preV C a c e p hc h hM hN hY hU hL f b y u d
  have hy := CostsAtMost.uniform (fun z : World k K =>
    S.ref_preV C a (frames z) c e p hc h hM hN hY f b y hH g)
  have ht := (hx.add hy).mul (by positivity : 0 ≤ D/(k:ℝ)^4)
  rw [← add_mul,← testPrice] at ht
  have he : D/(k:ℝ)^4*(testPrice H U L M N Y*testUnit k q) =
      D*testPrice H U L M N Y*scale k q := by
    have hk := h.size.pos
    rw [testUnit]
    field_simp
  rw [he] at ht
  refine ht.reduce fun z => ?_
  have hv := S.state_initial C a (frames z) p
  rw [Filtration.Last.sum_weight Finset.univ atB atB_inj
    (fun t _ => S.earlyA_last C a (frames z) c e _ t hc hv),← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => r.single (frames z) c e t _ hc
    (fun i => S.preV_past C a (frames z) c e i _ t hc hv)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
