import QuantumSwitch.Young.HookContent

/-!
# The negative-weight Weyl ratio

The final coordinate of the padded shape is zero. Changing it to −1
affects exactly one column of Weyl's product. With rows numbered from
zero, the ambient dimension here is d + 1.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {μ : YoungDiagram} {d k i : ℕ}

/-- h(μ−e_D)/h(μ), D=d+1. -/
def factor (d : ℕ) (μ : YoungDiagram) : ℝ :=
  ∏ i ∈ range d, ((d : ℝ) + 1 + node μ i) / (d + node μ i)

theorem node_pos (μ : YoungDiagram) (hi : i < d) : 0 < (d : ℝ) + node μ i := by
  unfold node
  linarith [show (i : ℝ) < d from by exact_mod_cast hi, Nat.cast_nonneg (α := ℝ) (μ.rowLen i)]

theorem factor_one (d : ℕ) (μ : YoungDiagram) : 1 ≤ factor d μ := by
  apply one_le_prod₀
  intro i hi
  exact (one_le_div (node_pos μ (mem_range.mp hi))).mpr (by linarith)

theorem factor_pos (d : ℕ) (μ : YoungDiagram) : 0 < factor d μ :=
  zero_lt_one.trans_le (factor_one d μ)

theorem factor_eq (h : μ.colLen 0 ≤ d) :
    factor d μ = residue (node μ) (-1) (range (d+1)) d := by
  rw [range_add_one, residue_at _ _ (notMem_range_self), factor, Young.ratio]
  refine prod_congr rfl fun i hi => ?_
  have hp := node_pos μ (mem_range.mp hi)
  rw [show node μ d = -(d : ℝ) by simp [node, row_zero h], show -(d : ℝ) - node μ i = -((d : ℝ) + node μ i) by ring]
  field_simp
  ring

/-- Weyl alternants also make sense for the single negative last row. -/
theorem factor_dimension (h : μ.colLen 0 ≤ d) :
    alternant (fun i => node μ i + if i = d then -1 else 0) (d+1) =
      weylR (d+1) μ * factor d μ := by
  rw [alternant_shift (i := d) (t := -1) (node_injective μ) (fun i => rfl), factor_eq h,
    weylR, ite_eq_left (by omega), ite_eq_left (by omega)]

theorem factor_ge (h : μ.colLen 0 ≤ k) (hk : k ≤ d) :
    ((d : ℝ) + 1 - k) ≤ factor d μ := by
  let F : ℕ → ℝ := fun i => ((d : ℝ) + 1 + node μ i) / (d + node μ i)
  have hp (i : ℕ) (hi : i < d) : 1 ≤ F i :=
    (one_le_div (node_pos μ hi)).mpr (by linarith)
  have ht (l : ℕ) (hl : l ≤ d) (hl' : k ≤ l) :
      (∏ i ∈ range l, F i) * ((d : ℝ) + 1 - l) =
        (∏ i ∈ range k, F i) * ((d : ℝ) + 1 - k) := by
    induction l, hl' using Nat.le_induction with
    | base => rfl
    | succ l hlk ih =>
      have hz : μ.rowLen l = 0 := row_zero (h.trans hlk)
      rw [prod_range_succ, mul_assoc, ← ih (by omega)]
      congr 1
      have hs : (l : ℝ) < d := by exact_mod_cast hl
      simp only [F, node, hz, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      rw [show (d : ℝ) + 1 - (l + 1) = d + (0 - (l : ℝ)) by ring,
        div_mul_cancel₀ _ (by linarith : (d : ℝ) + (0 - l) ≠ 0)]
      ring
  have ht' := ht d le_rfl hk
  rw [show (d : ℝ) + 1 - d = 1 by ring, mul_one] at ht'
  have hu : 1 ≤ ∏ i ∈ range k, F i :=
    one_le_prod₀ (fun i hi => hp i ((mem_range.mp hi).trans_le hk))
  change _ ≤ ∏ i ∈ range d, F i
  rw [ht']
  exact le_mul_of_one_le_left (by linarith [show (k : ℝ) ≤ d from by exact_mod_cast hk]) hu

end QuantumSwitch.Haar.Dual
