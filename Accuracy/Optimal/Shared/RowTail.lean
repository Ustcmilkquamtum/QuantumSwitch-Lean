import Accuracy.Optimal.Shared.RowRule

/-! # A directional bound for the first row of the released list -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {n q h : ℕ}

omit [Nonempty T] in
theorem boost_pos (w : T → ℂ) {θ : ℝ} (ht : 0 ≤ θ) : 0 ≤ boost w θ :=
  add_nonneg zero_le_one (smul_nonneg (sub_nonneg.mpr (Real.one_le_exp ht)) (ray_nonneg w))

theorem row_term (T : Type) [Fintype T] [DecidableEq T] [Nonempty T]
    (n : ℕ) (hh : 0 < h) {r : ℕ} (hr : r ≤ h) {b : ℝ} (hb : 0 ≤ b) :
    (b^r * (h.choose r : ℝ) / symDimension (Fintype.card T) h) •
        (1 - rowCut T n (h-1)) ≤
      (b^r / symDimension (Fintype.card T) r) • symTotal (wires T n) r := by
  have hp := symDimension_pos (k := Fintype.card T) Fintype.card_pos r
  have he := symTotal_lower T n (h-1) r
  rw [Nat.sub_add_cancel hh] at he
  refine le_trans ?_ (smul_le_smul_of_nonneg_left he (div_nonneg (pow_nonneg hb r) hp.le))
  rw [smul_smul,div_mul_eq_mul_div]
  exact smul_le_smul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) hp (symDimension_mono Fintype.card_pos hr))
    (rowCut_proj T n _).one_sub.nonneg

theorem RowRule.row_lower (F : RowRule T q) (hn : n ≤ q)
    (hh : 0 < h) {θ : ℝ} (ht : 0 ≤ θ) :
    (Real.exp (θ*h) / symDimension (Fintype.card T) h) • (1 - rowCut T n (h-1)) ≤
      ∑ j, F.weight j • wordPower n (boost (F.sample j) θ) := by
  by_cases hl : h ≤ n
  · let b := Real.exp θ - 1
    have hb : 0 ≤ b := sub_nonneg.mpr (Real.one_le_exp ht)
    have hs : Real.exp (θ*h) =
        ∑ r ∈ Finset.range (h+1), b^r * (h.choose r : ℝ) := by
      rw [mul_comm,Real.exp_nat_mul,← sub_add_cancel (Real.exp θ) 1,add_pow]
      simp only [b,one_pow,mul_one]
    rw [F.expand hn,hs,Finset.sum_div,Finset.sum_smul]
    refine le_trans (Finset.sum_le_sum (fun r hr =>
      row_term T n hh (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) hb)) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hl)) (fun r _ _ => ?_)
    exact smul_nonneg (div_nonneg (pow_nonneg hb r)
      (symDimension_pos Fintype.card_pos _).le) (symTotal_pos (wires_unitary T n) _)
  rw [rowCut_all T (by omega : n ≤ h-1),sub_self,smul_zero]
  exact Finset.sum_nonneg fun j _ => smul_nonneg (F.weight_nonneg j)
    (wordPower_nonneg n (boost_pos _ ht))

theorem RowRule.row_bound (F : RowRule T q) (hn : n ≤ q)
    (hh : 0 < h) {θ : ℝ} (ht : 0 ≤ θ) :
    1 - rowCut T n (h-1) ≤
      (symDimension (Fintype.card T) h * Real.exp (-θ*h)) •
        (∑ j, F.weight j • wordPower n (boost (F.sample j) θ)) := by
  have hp := symDimension_pos (k := Fintype.card T) Fintype.card_pos h
  have he := smul_le_smul_of_nonneg_left (F.row_lower hn hh ht)
    (mul_nonneg hp.le (Real.exp_pos (-θ*h)).le)
  have hc : symDimension (Fintype.card T) h * Real.exp (-θ*h) *
      (Real.exp (θ*h) / symDimension (Fintype.card T) h) = 1 := by
    rw [neg_mul,Real.exp_neg]
    field_simp
  rwa [smul_smul,hc,one_smul] at he

theorem symDimension_exp {k : ℕ} (h : ℕ) (t : ℝ) :
    symDimension k h ≤ Real.exp (t*k + Real.exp (-t)*(k+h)) := by
  let a := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have hb : (a^k * ((k+h).choose k : ℝ)) ≤ (a+1)^(k+h) := by
    rw [add_pow]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum (f := fun r => a^r * ((k+h).choose r : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
  have hc : symDimension k h ≤ ((k+h).choose k : ℝ) := by
    rw [symDimension,Nat.choose_symm_add (a := k) (b := h)]
    exact_mod_cast Nat.choose_le_choose h (Nat.sub_le _ _)
  have he : a^k * symDimension k h ≤ Real.exp a ^ (k+h) :=
    (mul_le_mul_of_nonneg_left hc (pow_nonneg ha.le k)).trans
      (hb.trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a) _))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul] at he
  push_cast at he
  rw [mul_neg,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),← Real.exp_add] at he
  rwa [mul_comm t,mul_comm (Real.exp (-t))]

theorem symDimension_decay {k h : ℕ} (hkh : k ≤ h)
    {θ : ℝ} (ht : 0 < θ) (hle : 32 * (k : ℝ) ≤ θ^2 * h) :
    symDimension k h ≤ Real.exp (θ*h/2) := by
  have hx : Real.exp (-(8/θ)) ≤ θ/8 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hy := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (8/θ))
      (show 0 ≤ θ/8 by positivity)
    rw [mul_comm (θ/8)]
    refine le_trans ?_ hy
    field_simp
    linarith
  have hc : 8/θ * k ≤ θ*h/4 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ht]
    nlinarith
  refine (symDimension_exp (k := k) h (8/θ)).trans (Real.exp_le_exp.mpr ?_)
  have he := mul_le_mul_of_nonneg_right hx (show 0 ≤ (k : ℝ) + h by positivity)
  have hf : (k : ℝ) ≤ h := by exact_mod_cast hkh
  nlinarith [mul_le_mul_of_nonneg_left hf ht.le]

theorem row_decay {k R h : ℕ} (hk : k ≤ R) {η θ : ℝ} (ha : η ≤ 1/4)
    (ht : 0 < θ) (ht' : θ ≤ 1) (hle : 32 * (R : ℝ) ≤ θ^2 * h) :
    symDimension k h * Real.exp (-θ*h) * Real.exp (6 * η * R) ≤ Real.exp (-(k : ℝ)) := by
  have hk' : (k : ℝ) ≤ R := by exact_mod_cast hk
  have hθ : θ^2 ≤ θ := by nlinarith
  have hs : θ^2 * (h : ℝ) ≤ θ * h := mul_le_mul_of_nonneg_right hθ (by positivity)
  have hh : θ * (h : ℝ) ≤ h := mul_le_of_le_one_left (by positivity) ht'
  have hf : k ≤ h := by
    have : (k : ℝ) ≤ h := by linarith
    exact_mod_cast this
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (symDimension_decay hf ht (by linarith)) (Real.exp_pos _).le)
      (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ (R : ℝ) by positivity)]

theorem equal_split_gain :
    (1/2 : ℝ) * (Real.exp (1/8) - 1) ≤ 1/2 * (1/4) := by
  have he := Real.add_one_le_exp (-(1/8 : ℝ))
  rw [Real.exp_neg,inv_eq_one_div,le_div_iff₀ (Real.exp_pos _)] at he
  linarith

theorem equal_split_tail {k R : ℕ} (hk : k ≤ R) :
    symDimension k (2048*R) * Real.exp (-(1/8) * ((2048*R : ℕ) : ℝ)) *
        Real.exp (6 * (1/4) * R) ≤ Real.exp (-(k : ℝ)) := by
  exact row_decay hk le_rfl (by norm_num) (by norm_num) (by push_cast; linarith)

end QuantumSwitch.Accuracy.Optimal.Shared
