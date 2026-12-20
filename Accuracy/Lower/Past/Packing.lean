import Accuracy.Lower.Past.Wave

/-!
# A norm bound for a family of Bell projections with two shared systems
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower.Reverse (Projector)

variable {U Z : Type} [Fintype U] [DecidableEq Z] (B : Finset Z)
  (T : Z → Module.End ℂ (U → ℂ)) {a : ℝ} (v : U → ℂ)

private theorem projected_cross {x y : U → ℂ} {P : Module.End ℂ (U → ℂ)}
    (hp : Projector P) (hx : P x = x) (ha : 0 ≤ a) (hy : weight (P y) = a^2 * weight y) :
    (overlap x y).re ≤ a / 2 * (weight x + weight y) := by
  have hh : overlap x y = overlap x (P y) := by rw [hp.adjoint,hx]
  rw [hh]
  refine (Complex.re_le_norm _).trans ((overlap_bound _ _).trans ?_)
  rw [hy,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha,mul_left_comm]
  refine (show a * (Real.sqrt (weight x) * Real.sqrt (weight y)) ≤
      a * ((weight x + weight y) / 2) from mul_le_mul_of_nonneg_left ?_ ha).trans_eq (by ring)
  nlinarith only [Real.sq_sqrt (weight_nonneg x),Real.sq_sqrt (weight_nonneg y),
    sq_nonneg (Real.sqrt (weight x) - Real.sqrt (weight y))]

theorem packed_sum (ha : 0 ≤ a) (hp : ∀ i ∈ B, Projector (T i))
    (ht : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → weight (T i (T j v)) = a^2 * weight (T j v)) :
    weight (∑ i ∈ B, T i v) ≤ (1 + B.card * a) * ∑ i ∈ B, weight (T i v) := by
  have hc (i : Z) (hi : i ∈ B) (j : Z) (hj : j ∈ B) :
      (overlap (T i v) (T j v)).re ≤ (if i = j then weight (T i v) else 0) +
        a/2 * (weight (T i v) + weight (T j v)) := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,overlap_self,Complex.ofReal_re]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity)
        (add_nonneg (weight_nonneg _) (weight_nonneg _)))
    rw [ite_eq_right h,zero_add]
    exact projected_cross (hp i hi) ((hp i hi).square _) ha (ht i hi j hj h)
  have hh := Finset.sum_le_sum (s := B) fun i hi =>
    Finset.sum_le_sum (s := B) fun j hj => hc i hi j hj
  have he : weight (∑ i ∈ B, T i v) =
      ∑ i ∈ B, ∑ j ∈ B, (overlap (T i v) (T j v)).re := by
    rw [← Complex.ofReal_re (weight _),← overlap_self,overlap_sum_left,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [overlap_sum_right,Complex.re_sum]
  rw [he]
  refine hh.trans_eq ?_
  rw [Finset.sum_congr rfl (g := fun i =>
      weight (T i v) + a/2 * (B.card * weight (T i v) + ∑ j ∈ B, weight (T j v))) ?_]
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul]
    ring
  · intro i hi
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,ite_eq_left hi,← Finset.mul_sum,
      Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]

theorem packed_bound (ha : 0 ≤ a) (hp : ∀ i ∈ B, Projector (T i))
    (ht : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → weight (T i (T j v)) = a^2 * weight (T j v)) :
    ∑ i ∈ B, weight (T i v) ≤ (1 + B.card * a) * weight v := by
  let S := ∑ i ∈ B, weight (T i v)
  have h := (overlap_sq v (∑ i ∈ B, T i v)).trans
    (mul_le_mul_of_nonneg_left (packed_sum B T v ha hp ht) (weight_nonneg _))
  have he : overlap v (∑ i ∈ B, T i v) = (S : ℂ) := by
    unfold S
    rw [overlap_sum_right,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i hi => (hp i hi).expectation v
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => weight_nonneg _
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at h
  change S ≤ _
  rcases hs.eq_or_lt with hz|hz
  · rw [← hz]
    exact mul_nonneg (by positivity) (weight_nonneg _)
  exact (mul_le_mul_iff_left₀ hz).mp (by unfold S at *; linarith only [h])

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
