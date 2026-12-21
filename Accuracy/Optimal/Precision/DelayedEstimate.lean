import Accuracy.Optimal.Precision.OrderedBounds
import Accuracy.Optimal.Precision.SectorDelta
import Accuracy.Optimal.Precision.PairPrice
import Accuracy.Optimal.Precision.OrderedTests
import Accuracy.Optimal.Precision.CommonBills

/-! # Last derivatives and the coincident dark defect -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem CostsAtMost.timed {q : ℕ} [NeZero k] {X : Type} [Fintype X]
    {F : World k K → Filtration X} {r : Fin q → ℕ} (hr : Injective r)
    {u : World k K → Fin q → X → ℂ}
    (last : ∀ w t, (F w).Last (r t) (u w t))
    {d : ℝ} (h : ∀ t, CostsAtMost (fun w => weight (u w t)) d) :
    CostsAtMost (fun w => weight (∑ t, u w t)) (q*d) := by
  have he := CostsAtMost.sum_const (x := fun t w => weight (u w t)) Finset.univ
    (fun t _ => h t)
  rw [Finset.card_univ,Fintype.card_fin] at he
  exact he.reduce fun w => (Filtration.Last.sum_weight Finset.univ r hr
    (fun t _ => last w t)).le

theorem SlotScale.late_eq {q : ℕ} (h : SlotScale q k) (K : ℕ) (D : ℝ) :
    (q:ℝ) * (tagCost K/(k:ℝ)^3 * (D*k*Optimal.load q k*(k+Optimal.load q k))) =
      (tagCost K * D)*scale k q := by
  have hk := h.pos
  rw [h.amount,scale]
  field_simp
  ring

theorem SlotScale.paired_le {q : ℕ} (h : SlotScale q k)
    {D W : ℝ} (hD : 1 ≤ D) (hW : 1 ≤ W) :
    D/(k:ℝ)^2 * (((k:ℝ)^2+q)*(W*(k+Optimal.load q k))) ≤
      (2*D*W)*scale k q := by
  have hk := h.pos
  have hL := h.pos_load
  calc
    _ ≤ D/(k:ℝ)^2 * ((2*q)*(W*(k+Optimal.load q k))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith [h.pairs]) (by positivity)) (by positivity)
    _ = (2*D*W)*(Optimal.load q k*(k+Optimal.load q k)) := by rw [h.amount]; field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show scale k q = (Optimal.load q k)^2*(k+Optimal.load q k) by unfold scale; ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith [h.one]) (by positivity)

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p : Trial K) {D W : ℝ} (h : S.Large) (hc : c ≠ e)
    (b : S.OrderedBounds C a D)

include hc h b

theorem lastB_cost :
    CostsAtMost (fun w => weight (∑ t, S.lastB C a (frames w) c e
      (S.state C a (frames w) p) t)) ((tagCost K * D)*scale k q) := by
  rw [← h.size.late_eq K D]
  refine CostsAtMost.timed atB_inj
    (F := fun w => (S.law C a (frames w)).filtration)
    (fun w t => S.lastB_last C a (frames w) c e _ t hc
      (S.state_initial C a (frames w) p)) (fun t => ?_)
  exact ((b.ordered p c e (Finset.Iio t) hc).mul
    (div_nonneg (tagCost_nn K) (show 0 ≤ (k:ℝ)^3 by positivity))).reduce fun w =>
      (S.normDark C a (frames w) c e t).scaled_sum (fun m =>
        S.orderedFree C a c e m (Finset.Iio t) (S.state C a (frames w) p))

theorem laterA_cost :
    CostsAtMost (fun w => weight (∑ t, S.laterA C a (frames w) c e
      (S.state C a (frames w) p) t)) ((tagCost K * D)*scale k q) := by
  rw [← h.size.late_eq K D]
  refine CostsAtMost.timed atA_inj
    (F := fun w => (S.law C a (frames w)).filtration)
    (fun w t => S.laterA_last C a (frames w) c e _ t hc
      (S.state_initial C a (frames w) p)) (fun t => ?_)
  exact ((b.reverse p c e (Finset.Iio t) hc).mul
    (div_nonneg (tagCost_nn K) (show 0 ≤ (k:ℝ)^3 by positivity))).reduce fun w =>
      (S.normFirst C a (frames w) c e t).scaled_sum (fun m =>
        S.reverseFree C a c e m (Finset.Iio t) (S.state C a (frames w) p))

theorem laterB_cost :
    CostsAtMost (fun w => weight (∑ t, S.laterB C a (frames w) c e
      (S.state C a (frames w) p) t)) ((tagCost K * D)*scale k q) := by
  rw [← h.size.late_eq K D]
  refine CostsAtMost.timed atB_inj
    (F := fun w => (S.law C a (frames w)).filtration)
    (fun w t => S.laterB_last C a (frames w) c e _ t hc
      (S.state_initial C a (frames w) p)) (fun t => ?_)
  exact ((b.reverse p c e (Finset.Iio t) hc).mul
    (div_nonneg (tagCost_nn K) (show 0 ≤ (k:ℝ)^3 by positivity))).reduce fun w =>
      (S.normLast C a (frames w) c e t h.size.load h.allowed hc).scaled_sum (fun m =>
        S.reverseFree C a c e m (Finset.Iio t) (S.state C a (frames w) p))

omit b in
theorem paired_cost (hD : 1 ≤ D) (hW : 1 ≤ W)
    (d : S.DefectLocal C a D) (w : S.HasSignedRows C a W) :
    CostsAtMost (fun z => weight (∑ t, S.paired C a (frames z) c e
      (S.state C a (frames z) p) t)) ((2*D*W)*scale k q) := by
  have hb := S.common_u C a c e p Finset.univ Finset.univ w hc
  rw [Finset.card_univ,Fintype.card_fin] at hb
  refine ((hb.mul (show 0 ≤ D/(k:ℝ)^2 by positivity)).mono
    (h.size.paired_le hD hW)).reduce fun z => ?_
  have hv := S.state_initial C a (frames z) p
  rw [Filtration.Last.sum_weight Finset.univ atB atB_inj
    (fun t _ => S.paired_last C a (frames z) c e _ t hc hv),Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ =>
    (d (frames z) c e t _ hc (fun l => S.u_before C a (frames z) c e t l _ hc hv)).trans
      (mul_le_mul_of_nonneg_left (S.u_extend C a (frames z) c e t _ hc hv) (by positivity))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
