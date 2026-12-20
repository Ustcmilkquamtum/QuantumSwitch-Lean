import QuantumSwitch.Haar.Dual.Ratio

/-!
# Computing the fixed-leg coefficient without classifying irreducibles

The compression onto a letter outside the old alphabet is the difference
between the last-leg traces for dimensions D+1 and D. One more finite
difference reduces its resolvent to the Weyl product.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {μ : YoungDiagram} {d i : ℕ}

theorem forward (h : μ.colLen 0 ≤ d) (hi : i < d) :
    upward (d+1) μ i = (1 + 1 / ((d : ℝ) + node μ i)) * upward d μ i := by
  rw [upward, ite_eq_left (by omega), upward, ite_eq_left hi, range_add_one,
    residue_away _ _ notMem_range_self (mem_range.mpr hi),
    show node μ d = -(d : ℝ) by simp [node,row_zero h], sub_neg_eq_add,
    add_comm (node μ i)]

theorem difference (h : μ.colLen 0 ≤ d) (hi : i ≤ d) :
    ((d : ℝ) + 1 + node μ i)⁻¹ * upward (d+1) μ i =
      upward (d+1) μ i - upward d μ i := by
  rcases hi.eq_or_lt with hi|hi
  · subst i
    rw [show node μ d = -(d : ℝ) by simp [node,row_zero h],
      show (d : ℝ) + 1 + -d = 1 by ring, inv_one, one_mul,
      show upward d μ d = 0 by rw [upward, ite_eq_right (by omega)],
      sub_zero]
  have hp := node_pos μ hi
  rw [forward h hi]
  field_simp [show (d : ℝ) + 1 + node μ i ≠ 0 by linarith]
  ring

theorem reciprocal (d : ℕ) (μ : YoungDiagram) :
    (factor d μ)⁻¹ =
      1 - ∑ i ∈ higher μ d, ((d : ℝ) + 1 + node μ i)⁻¹ * upward d μ i := by
  rw [sum_upward]
  have he := partial_fractions 1 (node_injective μ) (s := range d) (-((d : ℝ) + 1))
    (fun i hi => by linarith [node_pos μ (mem_range.mp hi)])
  have hf : (factor d μ)⁻¹ = Young.ratio (node μ) 1 (range d) (-((d : ℝ) + 1)) := by
    rw [factor, Young.ratio, ← prod_inv_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hp := node_pos μ (mem_range.mp hi)
    rw [inv_div, show -((d : ℝ) + 1) - node μ i = -((d : ℝ) + 1 + node μ i) by ring]
    field_simp [show (d : ℝ) + 1 + node μ i ≠ 0 by linarith]
    ring
  rw [hf, he, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show -((d : ℝ) + 1) - node μ i = -((d : ℝ) + 1 + node μ i) by ring, div_neg, one_mul, div_eq_mul_inv, mul_comm]

theorem fixed_coefficient (h : μ.colLen 0 ≤ d) :
    ∑ i ∈ higher μ d, ((d : ℝ) + 1 + node μ i)⁻¹ *
      (upward (d+2) μ i - upward (d+1) μ i) = (factor d μ)⁻¹ := by
  have hh : higher μ d = higher μ (d+1) := by
    ext i
    rw [mem_higher h, mem_higher (h.trans (by omega))]
  have hc : ∑ i ∈ higher μ d, ((d : ℝ) + 1 + node μ i)⁻¹ * upward (d+1) μ i = 1 := by
    have he := sum_congr (s₁ := higher μ d) rfl fun i hi =>
      difference h (((mem_higher h).mp hi).le.trans h)
    rw [he, sum_sub_distrib, upward_sum]
    rw [hh, upward_sum, Nat.cast_add, Nat.cast_one]
    ring
  have hd (i) (hi : i ∈ higher μ d) :
      upward (d+2) μ i - upward (d+1) μ i = upward (d+1) μ i - upward d μ i := by
    have hl := ((mem_higher h).mp hi).le.trans h
    rw [← difference h hl, forward (d := d+1) (h.trans (by omega)) (by omega : i < d+1)]
    push_cast
    ring
  rw [sum_congr rfl (fun i hi => congrArg (((d : ℝ) + 1 + node μ i)⁻¹ * ·) (hd i hi)),
    reciprocal]
  simp only [mul_sub, sum_sub_distrib, hc]

end QuantumSwitch.Haar.Dual
