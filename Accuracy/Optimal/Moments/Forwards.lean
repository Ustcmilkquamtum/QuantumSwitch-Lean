import Accuracy.Optimal.Moments.Barrier

/-! # Summing the costs of moving toward the input -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {k n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {ℓ t B : ℝ}

variable {l m : ℕ} {D : ℝ}

theorem forward_mono (hd : 0 ≤ D) : forward k D n l ≤ forward k D n (l+1) := by
  have ht : 0 ≤ slope k D n := by unfold slope; positivity
  unfold forward
  gcongr
  omega

theorem forward_next (hd : 1 ≤ D) (hm : 64*D*m ≤ k) (hl : l ≤ m+m) :
    forward k D (n+1) l ≤ 4*D*forward k D n l := by
  have hp := zero_le_one.trans hd
  have hs : Real.exp (slope k D l) ≤ 4 :=
    (Real.exp_le_exp.mpr (slope_small hd hm hl)).trans (by linarith [Real.exp_one_lt_three])
  unfold forward
  rw [pow_succ',show slope k D (n+1) * l = slope k D l + slope k D n * l by
    unfold slope; push_cast; ring,Real.exp_add]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
    (by positivity)).trans_eq (by ring)

theorem forward_step (hd : 1 ≤ D) (hm : 64*D*m ≤ k) (hl : l ≤ m+m) :
    forward k D n l + n*(8/(k:ℝ))*forward k D (n+1) l ≤ forward k D n (l+1) := by
  have hp := zero_le_one.trans hd
  have hf := forward_nn (n := n) (s := l) (k := k) hp
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (slope k D n)) hf
  have ht := forward_next (n := n) hd hm hl
  refine (add_le_add_right (mul_le_mul_of_nonneg_left ht (by positivity)) _).trans ?_
  rw [show forward k D n (l+1) = Real.exp (slope k D n) * forward k D n l by
    unfold forward; rw [mul_left_comm,← Real.exp_add]; push_cast; ring_nf]
  exact le_trans (le_of_eq (by unfold slope; ring)) he

theorem radius_forward (hd : 0 ≤ D) : radius k D n ≤ forward k D n 0 := by
  have ht : 0 ≤ slope k D n := by unfold slope; positivity
  unfold radius bulk forward
  rw [Nat.cast_zero]
  gcongr
  simp

end QuantumSwitch.Accuracy.Optimal.Moments
