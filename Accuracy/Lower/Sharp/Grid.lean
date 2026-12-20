import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An exact quadrature on the roots of -1

On N equally spaced half-step points the squared norm of the geometric
sum is a positive weight. Its moments through degree N are affine in the
degree. At N = 2m the middle moment vanishes, so this quadrature extracts
the derivative of a polynomial of degree m on a real diameter.
-/

open Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Sharp

def root (N : ℕ) : ℂ := exp (2 * Real.pi * I / N)
def offset (N : ℕ) : ℂ := exp (Real.pi * I / N)
def point (N j : ℕ) : ℂ := offset N * root N ^ j

variable {N : ℕ}

theorem primitive (hn : 0 < N) : IsPrimitiveRoot (root N) N :=
  Complex.isPrimitiveRoot_exp _ hn.ne'

@[simp] theorem point_norm (N j : ℕ) : ‖point N j‖ = 1 := by
  simp [point, root, offset, norm_pow, Complex.norm_exp, Complex.div_re]

theorem point_pow (hn : 0 < N) (j : ℕ) : point N j ^ N = -1 := by
  have hn' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [point, mul_pow, ← pow_mul, mul_comm j, pow_mul, (primitive hn).pow_eq_one,
    one_pow, mul_one, offset, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  field_simp

theorem vanish {s : ℕ} (hs : 0 < s) (hl : s < N) :
    (∑ j ∈ range N, point N j ^ s) = 0 := by
  have h := primitive (hs.trans hl)
  have hsum : (∑ j ∈ range N, (root N ^ s) ^ j) = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr
      (h.pow_ne_one_of_pos_of_lt hs.ne' hl))
    rw [geom_sum_mul, ← pow_mul, mul_comm s, pow_mul, h.pow_eq_one, one_pow, sub_self]
  have e (j : ℕ) : (root N ^ j) ^ s = (root N ^ s) ^ j := by
    rw [← pow_mul, mul_comm j, pow_mul]
  simp only [point, mul_pow, e, ← Finset.mul_sum, hsum, mul_zero]

private theorem orthogonal_lt {s t : ℕ} (ht : t < s) (hs : s < N) :
    (∑ j ∈ range N, point N j ^ s * conj (point N j ^ t)) = 0 := by
  refine Eq.trans (b := ∑ j ∈ range N, point N j ^ (s-t)) ?_ (vanish (by omega) (by omega))
  apply Finset.sum_congr rfl
  intro j _
  have hz : point N j ^ t * conj (point N j ^ t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, point_norm]
    simp
  rw [show point N j ^ s = point N j ^ (s-t) * point N j ^ t by
    rw [← pow_add, Nat.sub_add_cancel ht.le], mul_assoc, hz, mul_one]

theorem orthogonal {s t : ℕ} (hs : s < N) (ht : t < N) :
    (∑ j ∈ range N, point N j ^ s * conj (point N j ^ t)) =
      if s = t then (N:ℂ) else 0 := by
  rcases lt_trichotomy t s with h|h|h
  · rw [ite_eq_right h.ne', orthogonal_lt h hs]
  · subst t
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, point_norm]
    simp
  · rw [ite_eq_right h.ne]
    have hp := congrArg (conj : ℂ → ℂ) (orthogonal_lt h ht)
    simpa only [map_sum, map_mul, starRingEnd_self_apply, mul_comm, map_zero] using hp

def block (N : ℕ) (z : ℂ) : ℂ := ∑ s ∈ range N, z ^ s
def weight (N : ℕ) (z : ℂ) : ℝ := ‖block N z‖^2

theorem weight_eq (N : ℕ) (z : ℂ) :
    (weight N z : ℂ) = block N z * conj (block N z) := by
  rw [weight, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem one_block {s : ℕ} (hs : s < N) :
    (∑ j ∈ range N, point N j ^ s * conj (block N (point N j))) = N := by
  simp only [block, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ t ∈ range N, if s = t then (N:ℂ) else 0) ?_ ?_
  · exact Finset.sum_congr rfl (fun t ht => orthogonal hs (mem_range.mp ht))
  · simp [hs]

def quad (N : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∑ j ∈ range N, (weight N (point N j) : ℂ) * f (point N j)

theorem total (N : ℕ) : quad N (fun _ => 1) = (N : ℂ)^2 := by
  simp only [quad, mul_one, weight_eq, show ∀ z : ℂ,
    block N z * conj (block N z) = ∑ s ∈ range N, z ^ s * conj (block N z)
      from fun z => Finset.sum_mul _ (fun s => z ^ s) _]
  rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ _s ∈ range N, (N:ℂ)) ?_ ?_
  · exact Finset.sum_congr rfl (fun s hs => one_block (mem_range.mp hs))
  · simp [sq]

theorem moment_step {s : ℕ} (hs : s < N) :
    quad N (fun z => z ^ (s+1)) - quad N (fun z => z ^ s) = -2 * (N:ℂ) := by
  have hn : 0 < N := by omega
  unfold quad
  rw [← Finset.sum_sub_distrib, ← one_block hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hb : block N (point N j) * (point N j - 1) = -2 := by
    rw [block, geom_sum_mul, point_pow hn]
    norm_num
  simp only [weight_eq, pow_succ]
  linear_combination point N j ^ s * conj (block N (point N j)) * hb

theorem moment {s : ℕ} (hs : s ≤ N) :
    quad N (fun z => z ^ s) = (N : ℂ) * (N - 2 * (s:ℂ)) := by
  induction s with
  | zero => simp [total, sq]
  | succ s ih =>
    rw [sub_eq_iff_eq_add.mp (moment_step hs), ih (by omega), Nat.cast_succ]
    ring

end QuantumSwitch.Accuracy.Lower.Sharp
