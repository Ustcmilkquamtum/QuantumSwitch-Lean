import QuantumSwitch.Young.Neighbours

/-! # Weyl's product and its one-row ratios -/

open Finset
noncomputable section
namespace QuantumSwitch.Young

variable {x y : ℕ → ℝ} {i j d : ℕ} {t : ℝ}

def columnProduct (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ range j, (x i - x j) / ((j : ℝ) - i)

def alternant (x : ℕ → ℝ) (d : ℕ) : ℝ := ∏ j ∈ range d, columnProduct x j

theorem column_shift (hx : Function.Injective x)
    (h : ∀ k, y k = x k + if k = i then t else 0) (j : ℕ) :
    columnProduct y j = columnProduct x j *
      if j = i then ratio x t (range j) (x j)
      else if i < j then (1 + t / (x i - x j)) else 1 := by
  by_cases he : j = i
  · subst i
    rw [ite_eq_left rfl, columnProduct,columnProduct,ratio,← prod_mul_distrib]
    apply prod_congr rfl
    intro k hk
    have hkj := mem_range.mp hk
    have hne := sub_ne_zero.mpr (hx.ne hkj.ne')
    rw [h,h,ite_eq_left rfl,ite_eq_right hkj.ne,add_zero]
    rw [← neg_sub (x j) (x k), show x k - (x j + t) = -(x j - x k + t) by ring]
    field_simp
  rw [ite_eq_right he]
  have hq : (if i < j then 1 + t / (x i - x j) else 1) =
      ∏ k ∈ range j, if k = i then 1 + t / (x i - x j) else 1 := by
    simp
  rw [hq, columnProduct,columnProduct,← prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  rw [h,h,ite_eq_right he, add_zero (x j)]
  by_cases e : k = i
  · subst k
    rw [ite_eq_left rfl,ite_eq_left rfl,show x i + t - x j = (x i - x j) + t by ring]
    have hne := sub_ne_zero.mpr (hx.ne (Ne.symm he))
    field_simp
  simp [e]

theorem alternant_shift (hx : Function.Injective x)
    (h : ∀ k, y k = x k + if k = i then t else 0) (d : ℕ) :
    alternant y d = alternant x d *
      if i < d then residue x t (range d) i else 1 := by
  induction d with
  | zero => simp [alternant]
  | succ d ih =>
    have hs (z : ℕ → ℝ) : alternant z (d+1) = alternant z d * columnProduct z d :=
      prod_range_succ _ _
    rw [hs,hs,ih,column_shift hx h]
    rcases lt_trichotomy i d with hlt|rfl|hlt
    · rw [ite_eq_left hlt,ite_eq_right hlt.ne',ite_eq_left hlt,ite_eq_left (by omega),
        range_add_one, residue_away _ _ notMem_range_self (mem_range.mpr hlt)]
      ring
    · rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self _),
        range_add_one, residue_at _ _ notMem_range_self]
      ring
    rw [ite_eq_right hlt.not_gt,ite_eq_right hlt.ne,ite_eq_right hlt.not_gt,
      ite_eq_right (by omega)]
    ring

def weylR (d : ℕ) (μ : YoungDiagram) : ℝ :=
  if μ.colLen 0 ≤ d then alternant (node μ) d else 0

variable {μ ν : YoungDiagram}

theorem weylR_pos (hd : μ.colLen 0 ≤ d) : 0 < weylR d μ := by
  rw [weylR,ite_eq_left hd,alternant]
  apply prod_pos
  intro j _
  apply prod_pos
  intro i hi
  have hlt := mem_range.mp hi
  exact div_pos (sub_pos.mpr (node_gap μ hlt)) (sub_pos.mpr (Nat.cast_lt.mpr hlt))

theorem weylR_bot (d : ℕ) : weylR d ⊥ = 1 := by
  have hd : (⊥ : YoungDiagram).colLen 0 = 0 := by simp [YoungDiagram.colLen_eq_card,YoungDiagram.col]
  rw [weylR,ite_eq_left (by omega),alternant]
  refine prod_eq_one fun j _ => prod_eq_one fun i hi => ?_
  have he (i : ℕ) : node ⊥ i = -(i : ℝ) := by rw [node,row_zero (by omega)];simp
  rw [he,he, neg_sub_neg, div_self (sub_ne_zero.mpr
    (Nat.cast_lt.mpr (mem_range.mp hi)).ne')]

theorem Adds.weylR_up (h : Adds μ ν (i,j)) (hd : μ.colLen 0 ≤ d) :
    weylR d ν = weylR d μ * upward d μ i := by
  rw [weylR,weylR,ite_eq_left hd,upward,h.height]
  by_cases hi : i < d
  · rw [ite_eq_left (max_le hd hi),alternant_shift (node_injective μ) h.shift,ite_eq_left hi,ite_eq_left hi]
  rw [ite_eq_right (by omega),ite_eq_right hi,mul_zero]

theorem Adds.weylR_down (h : Adds μ ν (i,j)) (hd : ν.colLen 0 ≤ d) :
    weylR d μ = weylR d ν * residue (Young.node ν) (-1) (range d) i := by
  have hi := h.down.lt.trans_le hd
  have hm : μ.colLen 0 ≤ d := (le_max_left _ _).trans (h.height.symm.le.trans hd)
  have hs (k : ℕ) : Young.node μ k = Young.node ν k + if k = i then (-1 : ℝ) else 0 := by
    rw [h.shift]
    split <;> ring
  rw [weylR,weylR,ite_eq_left hd,ite_eq_left hm,alternant_shift (node_injective ν) hs,
    ite_eq_left hi]

end QuantumSwitch.Young
