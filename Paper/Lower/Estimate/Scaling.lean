import Paper.Lower.Estimate.ScalarForm
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Subquadratic subsequences, rank fraction and window width -/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Estimate

structure Subquadratic (d q : ℕ → ℕ) : Prop where
  dim : Tendsto d atTop atTop
  budget : ∀ n, q n ≤ d n ^ 2
  ratio : Tendsto (fun n => (q n:ℝ) / (d n:ℝ)^2) atTop (𝓝 0)

def fraction (d : ℕ → ℕ) (t : ℝ) (n : ℕ) := ⌊t * d n⌋₊

variable {d q r j : ℕ → ℕ} {t : ℝ}

theorem fraction_large (hd : Tendsto d atTop atTop) (ht : 0 < t) :
    Tendsto (fraction d t) atTop atTop :=
  (tendsto_nat_floor_mul_atTop t ht).comp hd

theorem fraction_ratio (hd : Tendsto d atTop atTop) (ht : 0 < t) :
    Tendsto (fun n => (fraction d t n:ℝ) / d n) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop.comp hd)

theorem fraction_le (d : ℕ → ℕ) (ht : t ≤ 1) (n : ℕ) : fraction d t n ≤ d n :=
  (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg (d n)) ht)).trans_eq (Nat.floor_natCast _)

theorem fraction_half (d : ℕ → ℕ) (ht : 0 < t) (hu : t ≤ 1/2)
    {n : ℕ} (hn : 0 < d n) : (fraction d t n:ℝ) / d n ≤ 1/2 := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < d n)]
  exact (Nat.floor_le (by positivity : 0 ≤ t * d n)).trans
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))

theorem compose_ratio (hr : Tendsto r atTop atTop)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 t))
    (hjr : Tendsto (fun n => (j n:ℝ) / r n) atTop (𝓝 t)) :
    Tendsto (fun n => (j n:ℝ) / d n) atTop (𝓝 (t^2)) := by
  rw [sq]
  refine (hjr.mul hrd).congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_div_cancel₀ (by positivity : (r n:ℝ) ≠ 0)

theorem Subquadratic.sqrt_zero (h : Subquadratic d q) :
    Tendsto (fun n => Real.sqrt (q n) / d n) atTop (𝓝 0) := by
  simpa [Real.sqrt_div (Nat.cast_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
    using h.ratio.sqrt

theorem Subquadratic.scaled (h : Subquadratic d q) (ht : 0 < t)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 t)) :
    Tendsto (fun n => ((q n:ℝ) / r n) / d n) atTop (𝓝 0) := by
  have hw := h.ratio.div hrd ht.ne'
  rw [zero_div] at hw
  refine hw.congr' ?_
  filter_upwards [h.dim.eventually (eventually_gt_atTop 0)] with n hn
  change (q n:ℝ) / (d n:ℝ)^2 / ((r n:ℝ)/d n) = _
  rw [div_div_eq_mul_div,div_right_comm (q n:ℝ) (r n:ℝ)]
  congr 1
  field_simp

end QuantumSwitch.Paper.Lower.Estimate
