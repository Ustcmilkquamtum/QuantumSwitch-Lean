import Accuracy.Optimal.Precision.SlotScale

/-! # Pricing the free ordered transfers -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

set_option maxHeartbeats 600000

def orderPrice (E H D W U : ℝ) := 2*D*W + D*(2*U+2*(H*E+1))

theorem orderPrice_pos {E H D W U : ℝ} (hE : 0 ≤ E) (hH : 1 ≤ H) (hD : 1 ≤ D)
    (hW : 1 ≤ W) (hU : 1 ≤ U) : 0 ≤ orderPrice E H D W U := by
  unfold orderPrice
  positivity

namespace SlotScale

variable {k q : ℕ} {E H D W U : ℝ} (h : SlotScale q k)
   (hE : 0 ≤ E) (hH : 1 ≤ H) (hD : 1 ≤ D) (hW : 1 ≤ W) (hU : 1 ≤ U)

include h

theorem two_slots (T : Finset (Fin q)) :
    (k:ℝ)^2+T.card ≤ 2*q := by
  rw [two_mul]
  exact add_le_add h.pairs (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq
    (Fintype.card_fin _)))

theorem degree : (k:ℝ)^2 ≤ (q:ℝ)*k^3*Optimal.load q k := by
  exact (h.pairs.trans (le_mul_of_one_le_right (Nat.cast_nonneg q)
    (one_le_pow₀ h.base))).trans (le_mul_of_one_le_right (by positivity) h.one)

include hE hH hD hW hU

theorem ordered_est (T : Finset (Fin q)) :
    D/k * (((k:ℝ)^2+T.card)*(W*(k+Optimal.load q k))) ≤
      orderPrice E H D W U*k*Optimal.load q k*(k+Optimal.load q k) := by
  have hk := h.pos
  have hL := h.pos_load
  calc
    _ ≤ D/k * (2*q*(W*(k+Optimal.load q k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.two_slots T) (by positivity))
        (by positivity)
    _ = 2*D*W*k*Optimal.load q k*(k+Optimal.load q k) := by rw [h.amount]; field_simp
    _ ≤ _ := by
      unfold orderPrice
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hk.le)
        hL.le) (by positivity)

theorem reverse_est (T : Finset (Fin q)) :
    D/(k:ℝ)^4 * ((((k:ℝ)^2+T.card)*(U*(k:ℝ)^3*Optimal.load q k)) +
      2*(H*k*Optimal.load q k * (q*(E * (k:ℝ)^2)) + (k:ℝ)^2)) ≤
      orderPrice E H D W U*k*Optimal.load q k*(k+Optimal.load q k) := by
  have hk := h.pos
  have hL := h.pos_load
  calc
    _ ≤ D/(k:ℝ)^4 * ((2*q*(U*(k:ℝ)^3*Optimal.load q k)) +
         2*(H*k*Optimal.load q k * (q*(E * (k:ℝ)^2)) + q*(k:ℝ)^3*Optimal.load q k)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (h.two_slots T) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.degree) (by positivity))) (by positivity)
    _ = D*(2*U+2*(H*E+1))*k*Optimal.load q k*Optimal.load q k := by rw [h.amount]; field_simp
    _ ≤ _ := by
      unfold orderPrice
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity)) hk.le) hL.le)
        (le_add_of_nonneg_left hk.le) hL.le (by positivity)

end SlotScale

end QuantumSwitch.Accuracy.Optimal.Precision
