import Accuracy.Lower.Sharp.Grid
import Accuracy.Lower.Bernstein

/-!
# Sharp Bernstein estimate on a real diameter

Multiplication by the coordinate increases the degree by one. On the
unit circle it takes a difference of two successive shifts of the
positive quadrature. Keeping these shifts in the induction gives the
exact derivative bound mB.
-/

open Finset Complex
noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Sharp

structure Certificate (m : ℕ) (f : ℂ → ℂ) (d : ℂ) : Prop where
  derivative : HasDerivAt f d 0
  extract : ∀ N a : ℕ, a + 2*m ≤ N →
    quad N (fun z => z ^ (m+a) * f (diam z)) =
      (N:ℂ) * (((N:ℂ) - 2*((m:ℂ)+a)) * f 0 + 2*I*d)

namespace Certificate
variable {m : ℕ} {f g : ℂ → ℂ} {d e : ℂ}

theorem const (m : ℕ) (u : ℂ) : Certificate m (fun _ => u) 0 where
  derivative := hasDerivAt_const _ _
  extract := by
    intro N a h
    have hh := moment (show m + a ≤ N by omega)
    unfold quad at hh ⊢
    simp only [← mul_assoc, ← Finset.sum_mul, hh, Nat.cast_add, mul_zero, add_zero]

theorem sub (hf : Certificate m f d) (hg : Certificate m g e) :
    Certificate m (fun t => f t - g t) (d-e) where
  derivative := hf.derivative.sub hg.derivative
  extract := by
    intro N a h
    have h₁ := hf.extract N a h
    have h₂ := hg.extract N a h
    unfold quad at h₁ h₂ ⊢
    simp only [mul_sub, Finset.sum_sub_distrib, h₁, h₂]
    ring

private theorem shift (N m a : ℕ) (f g : ℂ → ℂ) :
    quad N (fun z => z ^ (m+1+a) * (f (diam z) + diam z * g (diam z))) =
      quad N (fun z => z ^ (m+(a+1)) * f (diam z)) +
        (-I/2) * (quad N (fun z => z ^ (m+(a+2)) * g (diam z)) -
          quad N (fun z => z ^ (m+a) * g (diam z))) := by
  unfold quad
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hz : point N j ≠ 0 := norm_ne_zero_iff.mp (by simp)
  dsimp only [diam]
  rw [show m+1+a = m+a+1 by omega, ← Nat.add_assoc m a 1,
    ← Nat.add_assoc m a 2, pow_succ, pow_add]
  field_simp
  ring

theorem next (hf : Certificate m f d) (hg : Certificate m g e) :
    Certificate (m+1) (fun t => f t + t * g t) (d + g 0) where
  derivative := by
    have ht := hf.derivative.add ((hasDerivAt_id' (0 : ℂ)).mul hg.derivative)
    simp only [one_mul, zero_mul, add_zero] at ht
    exact ht
  extract := by
    intro N a h
    rw [shift, hf.extract N (a+1) (by omega), hg.extract N (a+2) (by omega),
      hg.extract N a (by omega)]
    push_cast
    ring

theorem linear (hm : 0 < m) (a b : ℂ) :
    Certificate m (fun t => a + t * b) b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa using (const k a).next (const k b)

theorem bernstein (hf : Certificate m f d) (hm : 0 < m)
    {B : ℝ} (hb : ∀ t : ℝ, |t| ≤ 1 → ‖f t‖ ≤ B) : ‖d‖ ≤ (m:ℝ)*B := by
  let N := 2*m
  have hn (j : ℕ) : 0 ≤ weight N (point N j) := sq_nonneg _
  have hw : (∑ j ∈ range N, weight N (point N j)) = (N:ℝ)^2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast, quad, mul_one]
      using total N
  have he : quad N (fun z => z ^ m * f (diam z)) = (N:ℂ) * (2*I*d) := by
    simpa [N] using hf.extract N 0 (by simp [N])
  have hh : ‖(N:ℂ) * (2*I*d)‖ ≤ (N:ℝ)^2 * B := by
    rw [← he, ← hw, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    dsimp only
    rw [norm_mul, norm_mul, norm_pow, point_norm, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn j), diam_circle (point_norm ..)]
    exact mul_le_mul_of_nonneg_left (hb _ ((Complex.abs_im_le_norm _).trans_eq (point_norm ..))) (hn j)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_natCast] at hh
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  norm_num [N] at hh
  apply le_of_mul_le_mul_left _ (show 0 < 4*(m:ℝ) by positivity)
  linarith

end Certificate
end QuantumSwitch.Accuracy.Lower.Sharp
