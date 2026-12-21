import Accuracy.Optimal.Shared.Calibration.Cuts

/-! # Nets of admissible tuples in maximum operator norm -/

open Matrix QIT Module
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian

variable {k n j : ℕ} {c : ℝ}

def step (j : ℕ) : ℝ := ((2:ℝ)^j)⁻¹

theorem step_pos (j : ℕ) : 0 < step j := by unfold step; positivity

@[simp] theorem step_zero : step 0 = 1 := by simp [step]

theorem step_succ (j : ℕ) : step (j+1) = step j/2 := by
  rw [step,step,pow_succ,_root_.mul_inv_rev,div_eq_mul_inv,mul_comm]

theorem step_prev (j : ℕ) : step (j-1) ≤ 2*step j := by
  cases j with
  | zero => norm_num
  | succ j => rw [Nat.succ_sub_one,step_succ]; linarith

theorem step_end (j : ℕ) : step j ≤ 1/((j:ℝ)+1) := by
  have h : (j:ℝ)+1 ≤ 2^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
  rw [step,← one_div]
  exact one_div_le_one_div_of_le (by positivity) h

theorem mesh_size (n k j : ℕ) :
    (((2*(2^j)+1)^(4*n*k^2):ℕ):ℝ) ≤ Real.exp (12*n*(j+1)*k^2) := by
  have h : 2*(2:ℝ)^j+1 ≤ Real.exp (3*(j+1)) := by
    have hi : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    refine (show 2*(2:ℝ)^j+1 ≤ 3*(2:ℝ)^j by linarith).trans ?_
    refine (mul_le_mul (by linarith [Real.add_one_le_exp 3] : 3 ≤ Real.exp 3)
      (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 2] : 2 ≤ Real.exp 2) _)
        (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) h _).trans_eq ?_
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

structure Grid (c : ℝ) (j : ℕ) (s : Finset (Cuts k n)) : Prop where
  size : (s.card:ℝ) ≤ Real.exp (12*n*(j+1)*k^2)
  valid : ∀ P ∈ s, Admissible c P
  cover : ∀ P, Admissible c P → ∃ Q ∈ s, ‖P-Q‖ ≤ step j

theorem grid (c : ℝ) (k n j : ℕ) : ∃ s : Finset (Cuts k n), Grid c j s := by
  have hd : finrank ℝ (Cuts k n) = 4*n*k^2 := by
    simp only [Cuts,CMatrix,finrank_prod,finrank_pi_fintype,finrank_matrix,
      Complex.finrank_real_complex,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
      smul_eq_mul]
    ring
  obtain ⟨s,hs,hu,hc⟩ := net {P : Cuts k n | Admissible c P}
    (fun _ h => Admissible.unit h) (by positivity : 0 < 2^j)
  rw [hd] at hs
  refine ⟨s,(Nat.cast_le.mpr hs).trans (mesh_size n k j),hu,?_⟩
  intro P hP
  simpa only [step,Nat.cast_pow,Nat.cast_ofNat] using hc P hP

theorem nearby {P Q R : Cuts k n} (hq : ‖P-Q‖ ≤ step j)
    (hr : ‖P-R‖ ≤ step (j-1)) : ‖Q-R‖ ≤ 3*step j := by
  rw [norm_sub_rev] at hq
  exact (norm_sub_le_norm_sub_add_norm_sub Q P R).trans
    ((add_le_add hq (hr.trans (step_prev _))).trans_eq (by ring))

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
