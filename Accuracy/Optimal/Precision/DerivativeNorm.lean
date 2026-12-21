import Accuracy.Optimal.Precision.EnergyNorm
import Accuracy.Optimal.Precision.Detection

/-!
# Derivative rows at any slot of the actual circuit
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

def tagCost (K : ℕ) := (Fintype.card (Tag K):ℝ)^2

theorem tagCost_nn (K : ℕ) : 0 ≤ tagCost K := sq_nonneg _

theorem tagCost_one (K : ℕ) [NeZero K] : 1 ≤ tagCost K :=
  one_le_pow₀ (Nat.one_le_cast.mpr Fintype.card_pos)

variable [NeZero k] [NeZero K]

theorem RowNorm.free {X Y : Type} [Fintype X] [Fintype Y]
    {M : Pair k → Matrix Y X ℂ} {A : ℝ} (h : RowNorm (A / k) M)
    (v : X → ℂ) : (∑ i, weight (M i *ᵥ v)) ≤ A*k*weight v := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.each i v)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Pair,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul]
  have hk : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  exact le_of_eq (by field_simp)

omit [NeZero k] in
theorem RowNorm.scaled_sum {X Y : Type} [Fintype X] [Fintype Y]
    {M : Pair k → Matrix Y X ℂ} {A : ℝ} (h : RowNorm (A / k) M)
    (v : Pair k → X → ℂ) :
    weight ((k:ℂ)⁻¹ • ∑ i, M i *ᵥ v i) ≤ A/(k:ℝ)^3 * ∑ i, weight (v i) := by
  rw [weight_scale,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (h.sum_bound v) (sq_nonneg _)).trans ?_
  exact le_of_eq (by simp only [div_eq_mul_inv,inv_pow]; ring)

namespace World

variable (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (c e : Bit)

theorem change_first :
    RowNorm (tagCost K/k) (fun m => Iso.expose (fixedA G O F c e m)) :=
  (fixedA_bound G O F c e).mono (by
    rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) (tagCost_one K))

theorem change_dark :
    RowNorm (tagCost K/k) (fun m => Iso.expose (dB (B K) F c e m)) :=
  (dark_bound F c e).mono (by
    rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) (tagCost_one K))

theorem change_link {z : ℝ} (h : Prior.Allowed O z G) (hc : c ≠ e) :
    RowNorm (tagCost K*z^2/k) (fun m => Iso.expose (fixedB G O F c e m)) :=
  (fixedB_bound F h hc).mono (by rw [tagCost,div_eq_mul_inv]; exact le_of_eq (by ring))

theorem change_last {q : ℕ} (hl : Real.sqrt k ≤ load q k)
    (h : Prior.Allowed O (price q k) G) (hc : c ≠ e) :
    RowNorm (tagCost K/k) (fun m => Iso.expose (fixedB G O F c e m)) := by
  apply (change_link G O F c e h hc).mono
  refine div_le_div_of_nonneg_right (mul_le_of_le_one_right (tagCost_nn K) ?_) (by positivity)
  exact pow_le_one₀ (price_pos hl).le ((price_small hl).trans (by norm_num))

end World

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

theorem normFirst :
    RowNorm (tagCost K/k) (S.deltaFirst C a F c e s) :=
  (S.staged C a).row_insertA S.G S.O F s (change_first S.G S.O F c e)
    (div_nonneg (tagCost_nn K) (Nat.cast_nonneg _))

theorem normDark :
    RowNorm (tagCost K/k) (S.deltaB C a F c e s) :=
  (S.staged C a).row_insertB S.G S.O F s (change_dark F c e)
    (div_nonneg (tagCost_nn K) (Nat.cast_nonneg _))

theorem normLink {z : ℝ} (hz : Prior.Allowed S.O z S.G) (hc : c ≠ e) :
    RowNorm (tagCost K*z^2/k) (S.deltaLast C a F c e s) :=
  (S.staged C a).row_insertB S.G S.O F s (change_link S.G S.O F c e hz hc)
    (div_nonneg (mul_nonneg (tagCost_nn K) (sq_nonneg _)) (Nat.cast_nonneg _))

theorem normLast (hl : Real.sqrt k ≤ load q k)
    (hz : Prior.Allowed S.O (price q k) S.G) (hc : c ≠ e) :
    RowNorm (tagCost K/k) (S.deltaLast C a F c e s) :=
  (S.staged C a).row_insertB S.G S.O F s (change_last S.G S.O F c e hl hz hc)
    (div_nonneg (tagCost_nn K) (Nat.cast_nonneg _))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
