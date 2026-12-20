import QuantumSwitch.Young.SchurTrace

/-!
# Hook-content identity

We use the path count for the symmetric-group dimension. The identity
is derived by induction from the first two moments of the removal ratios.
-/

open Finset
noncomputable section
namespace QuantumSwitch.Young

variable {n d i j : ℕ} {μ ν : YoungDiagram}

def contentProduct (d : ℕ) (μ : YoungDiagram) : ℝ :=
  ∏ p ∈ μ.cells, ((d : ℝ) + content p)

theorem Adds.product (h : Adds μ ν (i,j)) (d : ℕ) :
    contentProduct d ν = (d + ((Young.total ν - Young.total μ : ℤ) : ℝ)) *
      contentProduct d μ := by
  rw [contentProduct,contentProduct,h.2,prod_insert h.1,h.total,add_sub_cancel_left]

theorem hook_content (hd : μ.colLen 0 ≤ d) :
    (specht μ : ℝ) * contentProduct d μ = (μ.card.factorial : ℝ) * weylR d μ := by
  generalize hn : μ.card = n
  induction n generalizing μ with
  | zero =>
    rw [bot_of_zero hn,weylR_bot,specht_zero (by rfl)]
    simp [contentProduct]
  | succ n ih =>
    rw [specht_sum hn hd,Nat.cast_sum,sum_mul]
    have he (i) (hi : i ∈ lower μ d) :
        (specht (shrink μ i) : ℝ) * contentProduct d μ =
        ((d + exitNode μ i) * residue (node μ) (-1) (range d) i) *
          ((n.factorial : ℝ) * weylR d μ) := by
      have hh := add_shrink ((mem_lower hd).mp hi)
      have hd' : (shrink μ i).colLen 0 ≤ d :=
        (le_max_left _ _).trans (hh.height.symm.le.trans hd)
      rw [hh.product,hh.exitNode, mul_left_comm,ih hd' (Nat.succ.inj (hh.size.symm.trans hn)),
        hh.weylR_down hd]
      ring
    rw [sum_congr rfl he, ← sum_mul,removal_sum hd,hn,Nat.factorial_succ,Nat.cast_mul]
    ring

theorem hook_cross (hd : μ.colLen 0 ≤ d) (h : Adds μ ν (i,j)) :
    weylR d ν * ((μ.card : ℝ) + 1) * specht μ =
      (d + ((total ν - total μ : ℤ) : ℝ)) * weylR d μ * specht ν := by
  by_cases hv : ν.colLen 0 ≤ d
  · have he := hook_content hv
    rw [h.product, h.size,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at he
    apply mul_left_cancel₀ (show (μ.card.factorial : ℝ) ≠ 0 by positivity)
    calc
      _ = (((μ.card : ℝ) + 1) * μ.card.factorial * weylR d ν) * specht μ := by ring
      _ = (d + ((total ν - total μ : ℤ) : ℝ)) *
          (specht μ * contentProduct d μ) * specht ν := by rw [← he];ring
      _ = _ := by rw [hook_content hd];ring
  have hi : i = d := by
    have := h.up.le
    rw [h.height] at hv
    omega
  subst i
  rw [h.node,node,row_zero hd,weylR,ite_eq_right hv]
  push_cast
  ring

theorem hook_ratio (hd : 0 < d) (hμ : μ.colLen 0 ≤ d) (h : Branch μ ν) :
    (weyl d ν : ℝ) / ((d : ℝ) * weyl d μ) =
      (1 + ((total ν - total μ : ℤ) : ℝ) / d) * specht ν /
        (((μ.card : ℝ) + 1) * specht μ) := by
  obtain ⟨⟨i,j⟩,ha⟩ := h
  have hp : 0 < (specht μ : ℝ) := Nat.cast_pos.mpr (specht_pos μ)
  have hu := weylR_pos hμ
  rw [weyl_cast,weyl_cast,div_eq_div_iff (by positivity) (by positivity),
    ← mul_assoc,hook_cross hμ ha]
  field_simp

end QuantumSwitch.Young
