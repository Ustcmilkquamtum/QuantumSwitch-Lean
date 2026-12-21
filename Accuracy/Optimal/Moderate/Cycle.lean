import Accuracy.Optimal.Moderate.PinMass

/-! # The two possible chronological halves of the closed signal -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {A : Type} {t s : Fin n} {C : Protocol k n}
  {M : Machine k n} {D : Fin n → Geometry k}


variable [NeZero k]

def cycle (X Y : Finset (Fin n)) (D : Fin n → Geometry k) (u v : State C) : ℂ :=
  ∑ s, ∑ t, if reversed X Y t s then
    overlap (contraction D t s u) (contraction D s t v) else 0

def closed (X Y : Finset (Fin n)) (D : Fin n → Geometry k) (u v : State C) : ℂ :=
  ∑ t ∈ X, ∑ s ∈ Y, overlap (contraction D t s u) (contraction D s t v)

omit [NeZero k] in
theorem re_order {A : Type} [Fintype A] (u v : A → ℂ) :
    (overlap u v).re = (overlap v u).re := by
  have h : overlap u v = conj (overlap v u) := by simp [overlap,mul_comm]
  rw [h,Complex.conj_re]

theorem closed_order {X Y : Finset (Fin n)} (hd : Disjoint X Y) (D : Fin n → Geometry k)
    (u v : State C) :
    (closed X Y D u v).re = (cycle X Y D u v).re + (cycle Y X D v u).re := by
  have he (f : Fin n → Fin n → ℂ) :
      ∑ t ∈ X, ∑ s ∈ Y, f t s = ∑ t, ∑ s, if t ∈ X ∧ s ∈ Y then f t s else 0 := by
    simp [ite_and,Finset.sum_ite_irrel]
  unfold closed cycle
  rw [he]
  conv => rhs; arg 1; arg 1; rw [Finset.sum_comm]
  simp only [Complex.re_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases ht : t ∈ X
  · by_cases hs : s ∈ Y
    · have h : t ≠ s := fun e => Finset.disjoint_left.mp hd ht (e ▸ hs)
      rcases lt_or_gt_of_ne h with h|h
      · simp [reversed,ht,hs,h,not_lt.mpr h.le,re_order]
      · simp [reversed,ht,hs,h,not_lt.mpr h.le]
    · simp [reversed,hs]
  · simp [reversed,ht]

omit [NeZero k] in
theorem weighted_cross {A : Type} [Fintype A] (u v : A → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * (overlap u v).re ≤ weight u + a^2 * weight v := by
  have h := mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (overlap_bound u v)) ha
  nlinarith only [h,sq_nonneg (Real.sqrt (weight u) - a * Real.sqrt (weight v)),
    Real.sq_sqrt (weight_nonneg u),congrArg (a^2 * ·) (Real.sq_sqrt (weight_nonneg v))]

theorem cycle_bound (M : Machine k n) (X Y : Finset (Fin n)) (D : Fin n → Geometry k)
    (u v : State C) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * (cycle X Y D u v).re ≤ 16 *
      (Ensemble.array M D (reversed X Y) u +
        a^2 * Ensemble.array M D (fun s t => reversed X Y t s) v) := by
  unfold cycle Ensemble.array
  conv => rhs; arg 2; arg 2; arg 2; rw [Finset.sum_comm]
  simp only [Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  by_cases h : reversed X Y t s
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,raw_weight M D h.2.2.ne',
      raw_weight M D h.2.2.ne]
    exact (weighted_cross _ _ ha).trans (le_of_eq (by ring))
  · simp [h]


end QuantumSwitch.Accuracy.Optimal.Moderate
