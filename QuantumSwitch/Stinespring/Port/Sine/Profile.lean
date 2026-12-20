import QuantumSwitch.Stinespring.Programming.Accuracy
import Mathlib.Algebra.BigOperators.Fin

/-!
# Normalized sine weights on a finite interval

The profile vanishes at both boundary sites. Its squared norm follows
from a telescoping sine sum. The three-term recurrence gives the precise
overlap of neighbouring translates.
-/

namespace QuantumSwitch.Port.Sine

open Real Finset

noncomputable section

def angle (L : ℕ) := π / ((L : ℝ) + 1)

def g (L k : ℕ) := Real.sqrt (2 / ((L : ℝ) + 1)) * sin ((k : ℝ) * angle L)

@[simp] theorem zero (L : ℕ) : g L 0 = 0 := by simp [g]

theorem edge (L : ℕ) : ((L : ℝ) + 1) * angle L = π := by
  exact mul_div_cancel₀ _ (by positivity)

@[simp] theorem endpoint (L : ℕ) : g L (L+1) = 0 := by simp [g, edge]

theorem angle_pos (L : ℕ) : 0 < angle L := by unfold angle; positivity

theorem angle_lt {L : ℕ} (h : 0 < L) : angle L < π := by
  rw [← edge L]
  exact lt_mul_of_one_lt_left (angle_pos L) (by simpa using (Nat.cast_pos.mpr h : (0:ℝ) < L))

theorem g_nonneg {L k : ℕ} (h : k ≤ L+1) : 0 ≤ g L k := by
  apply mul_nonneg (Real.sqrt_nonneg _)
  apply sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg (Nat.cast_nonneg _) (angle_pos _).le
  rw [← edge L]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (angle_pos _).le

private theorem telescope (x : ℝ) (k : ℕ) :
    4 * sin x * sin (((k : ℝ) + 1) * x) ^ 2 =
      2 * sin x + sin ((2 * k + 1) * x) - sin ((2 * (k + 1 : ℝ) + 1) * x) := by
  rw [show (2 * k + 1) * x = 2 * (((k : ℝ)+1)*x) - x by ring,
    show (2 * (k + 1 : ℝ) + 1) * x = 2 * (((k : ℝ)+1)*x) + x by ring,
    Real.sin_sub, Real.sin_add, Real.cos_two_mul_eq_one_sub]
  ring

private theorem square_sum (x : ℝ) (L : ℕ) :
    4 * sin x * (∑ k ∈ range L, sin (((k : ℝ)+1)*x) ^ 2) =
      2 * L * sin x + sin x - sin ((2 * (L : ℝ) + 1) * x) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, mul_add, ih, telescope]
    push_cast
    ring

theorem normalization {L : ℕ} (h : 0 < L) : ∑ k ∈ range L, g L (k+1) ^ 2 = 1 := by
  have hs := square_sum (angle L) L
  have hangle : (2 * (L : ℝ) + 1) * angle L = 2 * π - angle L := by
    linear_combination 2 * edge L
  rw [hangle, sin_two_pi_sub] at hs
  simp only [g, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / ((L : ℝ)+1)), Nat.cast_add,
    Nat.cast_one, ← Finset.mul_sum]
  have hx := Real.sin_pos_of_pos_of_lt_pi (angle_pos L) (angle_lt h)
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (ne_of_gt hx)
  linarith

theorem recurrence (L k : ℕ) :
    g L (k+1) * g L (k+2) + g L k * g L (k+1) =
      2 * cos (angle L) * g L (k+1) ^ 2 := by
  unfold g
  push_cast
  rw [show ((k : ℝ)+2)*angle L = ((k : ℝ)+1)*angle L + angle L by ring,
    show (k : ℝ)*angle L = ((k : ℝ)+1)*angle L - angle L by ring,
    Real.sin_add, Real.sin_sub]
  ring

theorem overlap {L : ℕ} (h : 0 < L) :
    ∑ k ∈ range (L+1), g L k * g L (k+1) = cos (angle L) := by
  have he := Finset.sum_congr (s₁ := range L) rfl (fun k _ => recurrence L k)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, normalization h, mul_one] at he
  let a (k : ℕ) := g L k * g L (k+1)
  have h₁ : (∑ k ∈ range (L+1), a k) = ∑ k ∈ range L, a k := by
    rw [sum_range_succ]
    simp [a]
  have h₂ : (∑ k ∈ range (L+1), a k) = ∑ k ∈ range L, a (k+1) := by
    rw [sum_range_succ']
    simp [a]
  change (∑ k ∈ range L, a (k+1)) + (∑ k ∈ range L, a k) = _ at he
  rw [← h₁, ← h₂] at he
  change (∑ k ∈ range (L+1), a k) = _
  linarith

def site (L : ℕ) (i : Fin (L+1)) := g L i.val

@[simp] theorem site_zero (L : ℕ) : site L 0 = 0 := zero L

theorem site_nonneg {L : ℕ} (i : Fin (L+1)) : 0 ≤ site L i := g_nonneg i.isLt.le

theorem site_sum {L : ℕ} (h : 0 < L) : ∑ i, site L i ^ 2 = 1 := by
  rw [show (∑ i, site L i ^ 2) = ∑ i ∈ range (L+1), g L i ^ 2 from
    Fin.sum_univ_eq_sum_range (fun i => g L i ^ 2) (L+1)]
  rw [sum_range_succ', normalization h, zero, zero_pow (by decide), add_zero]

theorem site_succ {L : ℕ} (i : Fin (L+1)) : site L (i+1) = g L (i.val+1) := by
  by_cases hi : i.val + 1 < L+1
  · exact congrArg (g L) (Fin.val_add_one_of_lt' hi)
  have he : i = Fin.last L := Fin.ext (by rw [Fin.val_last]; omega)
  rw [he, Fin.last_add_one, site_zero, Fin.val_last, endpoint]

theorem site_overlap {L : ℕ} (h : 0 < L) :
    ∑ i, site L i * site L (i+1) = cos (angle L) := by
  simp_rw [site_succ]
  exact (Fin.sum_univ_eq_sum_range (fun i => g L i * g L (i+1)) (L+1)).trans (overlap h)

end

end QuantumSwitch.Port.Sine
