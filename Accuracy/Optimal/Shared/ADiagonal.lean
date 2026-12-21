import Accuracy.Optimal.Precision.DirectWeights
import Accuracy.Optimal.Precision.EarlyA
import Accuracy.Optimal.Precision.InputPrices

/-! # The coincident link contribution at a B slot -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision.Setting
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

open Transcript World PhysicalPlan

private theorem slot_price (hs : SlotScale q k) :
    (q:ℝ)^3 * (price q k)^2 / (k:ℝ)^2 ≤ scale k q := by
  have hk := hs.pos
  have hL := hs.pos_load
  calc
    _ = (k:ℝ)^2/(16*load q k) := by rw [hs.amount,price]; field_simp; ring
    _ ≤ (k:ℝ)^2 := div_le_self (sq_nonneg _) (by linarith [hs.one])
    _ ≤ k * (load q k)^2 := by
      rw [sq (k:ℝ)]
      exact mul_le_mul_of_nonneg_left hs.key hk.le
    _ ≤ _ := by unfold scale; exact le_add_of_nonneg_left (by positivity)

variable [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Circuit k K (2*q)) (a : Tag K)
  (F : Frames k K) (c e : Bit) (p : Trial K) (h : S.Large) (hc : c ≠ e)
  {D : ℝ} (hD : 1 ≤ D) (d : S.CoincidentLocal C a D)

include h hc hD d

private theorem one_link (t : Fin q) :
    weight (S.aDiagonal C a F c e (S.state C a F p) t) ≤
      ((k:ℝ)⁻¹^2)^2 * (D*k * (tagCost K * (price q k)^2 / k *
        (q * (‖fee K S.B‖^2 * (k:ℝ)^2)))) := by
  let u l m := S.aFree C a c e l m (Finset.Iic t) (S.state C a F p)
  let v l := ∑ m, S.deltaLast C a F c e t m *ᵥ u l m
  have hb := S.normLink C a F c e t h.allowed hc
  have ht := tagCost_nn K
  have hv : (∑ l, weight (v l)) ≤ tagCost K * (price q k)^2 / k *
      (q * (‖fee K S.B‖^2 * (k:ℝ)^2)) := by
    refine (Finset.sum_le_sum fun l _ => hb.sum_bound (u l)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (S.free_a_total C a F c e (Finset.Iic t) p hc)
      (by positivity)
  rw [aDiagonal,weight_scale,norm_pow,norm_inv,Complex.norm_natCast]
  simp only [← Matrix.mulVec_sum]
  exact mul_le_mul_of_nonneg_left (((d.rough c e t hc).sum_bound v).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))) (by positivity)

theorem a_diagonal_cost :
    weight (∑ t, S.aDiagonal C a F c e (S.state C a F p) t) ≤
      (D*tagCost K*‖fee K S.B‖^2)*scale k q := by
  refine (weight_sum_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t _ => one_link S C a F c e p h hc hD d t)
    (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have := tagCost_nn K
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (slot_price h.size)
    (by positivity : 0 ≤ D*tagCost K*‖fee K S.B‖^2))
  have hk := h.size.pos
  exact le_of_eq (by field_simp)

end QuantumSwitch.Accuracy.Optimal.Precision.Setting
