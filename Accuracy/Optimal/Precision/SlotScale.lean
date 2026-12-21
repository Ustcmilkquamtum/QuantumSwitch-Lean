import Accuracy.Optimal.Ranges

/-! # Uniform scalar estimates for a large query budget -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

variable {k K : ℕ}
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

structure SlotScale (q k : ℕ) : Prop where
  large : 2 ≤ k
  load : Real.sqrt k ≤ Optimal.load q k

namespace SlotScale

variable {q : ℕ} (h : SlotScale q k)

include h

theorem two : 2 ≤ (k:ℝ) := by exact_mod_cast h.large

theorem base : 1 ≤ (k:ℝ) := by linarith [h.two]

theorem pos : 0 < (k:ℝ) := zero_lt_one.trans_le h.base

theorem one : 1 ≤ Optimal.load q k := (Real.one_le_sqrt.mpr h.base).trans h.load

theorem pos_load : 0 < Optimal.load q k := zero_lt_one.trans_le h.one

theorem key : (k:ℝ) ≤ (Optimal.load q k)^2 := by
  rw [← Real.sq_sqrt (Nat.cast_nonneg k)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h.load _

theorem amount : (q:ℝ) = k^2 * Optimal.load q k := by
  have hk : (k:ℝ) ≠ 0 := h.pos.ne'
  rw [Optimal.load]
  field_simp

theorem pairs : (k:ℝ)^2 ≤ q := by
  rw [h.amount]
  exact le_mul_of_one_le_right (sq_nonneg _) h.one

theorem order : (k:ℝ) ≤ q :=
  (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith [h.base]).trans h.pairs

theorem four : 4 ≤ (q:ℝ) := by nlinarith [h.two,h.pairs]

theorem slots : 1 ≤ (q:ℝ) := h.base.trans h.order

theorem slots_pos : 0 < (q:ℝ) := zero_lt_one.trans_le h.slots

theorem nat : 1 ≤ q := Nat.one_le_cast.mp h.slots

theorem load_le : k * Optimal.load q k ≤ q := by
  conv => rhs; rw [h.amount]
  exact mul_le_mul_of_nonneg_right (by nlinarith [h.base]) h.pos_load.le

theorem amount_sq : (q:ℝ) ≤ (k * Optimal.load q k)^2 := by
  conv => lhs; rw [h.amount]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [h.one]) (sq_nonneg _)

theorem indices : Fintype.card (Fin k × Fin k) ≤ q := by
  simp only [Fintype.card_prod,Fintype.card_fin,← pow_two]
  exact_mod_cast h.pairs

end SlotScale

theorem exp_allowance (A : ℝ) (ha : 1 ≤ A) (m : ℕ) :
    ∃ k₀ : ℕ, ∀ {k q : ℕ}, k₀ ≤ k → SlotScale q k →
      A * q * Real.exp (-(k * load q k / A)) ≤ ((q:ℝ)^m)⁻¹ := by
  let p := 2*(m+2)
  obtain ⟨j,hj⟩ := exists_nat_ge (A * (A^p * (p.factorial:ℝ)))
  refine ⟨j,?_⟩
  intro k q hjk h
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hL := h.pos_load
  have hq := h.slots_pos
  have H : (q:ℝ)^(m+2) ≤ (k * load q k)^p := by
    rw [show p = 2*(m+2) from rfl,pow_mul]
    exact pow_le_pow_left₀ hq.le h.amount_sq _
  have H' : A * (A^p * (p.factorial:ℝ)) ≤ (q:ℝ) :=
    hj.trans ((Nat.cast_le.mpr hjk).trans h.order)
  have hp : 0 < (p.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Real.exp_neg,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by positivity),
    one_mul]
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) p)
  rw [div_pow,le_div_iff₀ hp,le_div_iff₀ (pow_pos hA _)]
  calc
    _ = A * (A^p * (p.factorial:ℝ)) * (q:ℝ)^(m+1) := by rw [pow_succ]; ring
    _ ≤ (q:ℝ) * (q:ℝ)^(m+1) := mul_le_mul_of_nonneg_right H' (by positivity)
    _ = (q:ℝ)^(m+2) := by rw [show m+2 = (m+1)+1 from rfl,pow_succ]; ring
    _ ≤ _ := H

end QuantumSwitch.Accuracy.Optimal.Precision
