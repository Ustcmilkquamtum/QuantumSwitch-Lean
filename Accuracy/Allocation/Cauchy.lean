import Accuracy.Allocation.Bank

/-! # Moving between physical and projected experiments under a moment bound -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

theorem pair_cross {M : CMatrix A} {w : ℝ} (hw : 0 < w) (hm : ‖M‖ ≤ 3*w)
    (X Y : Matrix A B ℂ) :
    |pair M X Y| ≤ 3 * (Real.sqrt (mass X) * Real.sqrt (w^2 * mass Y)) := by
  unfold pair
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  refine (dual_bound _ M (by positivity) hm).trans ?_
  refine (mul_le_mul_of_nonneg_left (purified_cross _ _) (by positivity)).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw.le]
  exact le_of_eq (by ring)

omit [DecidableEq A] in
theorem pair_adjoint (M : CMatrix A) (X Y : Matrix A B ℂ) :
    pair M X Y = pair Mᴴ Y X := by
  have he : (M * Y * Xᴴ)ᴴ = X * Yᴴ * Mᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [pair,pair,Matrix.mul_assoc Mᴴ,Matrix.trace_mul_comm Mᴴ,← he,
    Matrix.trace_conjTranspose]
  simp

omit [DecidableEq A] in
theorem pair_change (M : CMatrix A) (X X' Y Y' : Matrix A B ℂ) :
    pair M X Y - pair M X' Y' = pair M (X-X') Y + pair Mᴴ (Y-Y') X' := by
  rw [pair_adjoint Mᴴ,Matrix.conjTranspose_conjTranspose]
  simp only [pair,Matrix.conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.trace_sub,Complex.sub_re]
  ring

theorem expect_mono {M M' : CMatrix A} (h : M ≤ M') (X : Matrix A B ℂ) :
    expect M X ≤ expect M' X := by
  simp only [expect,pair,Matrix.mul_assoc]
  exact pair_mono h (posSemidef_self_mul_conjTranspose _).nonneg

theorem expect_scale {M : CMatrix A} {w : ℝ} (hm : M ≤ w • (1 : CMatrix A))
    (X : Matrix A B ℂ) :
    expect M X ≤ w * mass X := by
  refine (expect_mono hm X).trans_eq ?_
  rw [expect,pair,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,real_trace_smul,mass]

section sum
variable {J : Type} [Fintype J] {U V : J → Type} [∀ j, Fintype (U j)]
  [∀ j, DecidableEq (U j)] [∀ j, Fintype (V j)] {w : J → ℝ}
  {M : ∀ j, CMatrix (U j)} {X X' Y Y' : ∀ j, Matrix (U j) (V j) ℂ}
  {N ε : ℝ}

theorem weighted_cross (hw : ∀ j, 0 < w j) (hm : ∀ j, ‖M j‖ ≤ 3*w j)
    (_hε : 0 ≤ ε) (hn : 0 ≤ N)
    (hx : ∑ j, mass (X j) ≤ 65536 * N * ε)
    (hy : ∑ j, (w j)^2 * mass (Y j) ≤ 4096 * N) :
    |∑ j, pair (M j) (X j) (Y j)| ≤ 49152 * N * Real.sqrt ε := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => pair_cross (hw j) (hm j) _ _).trans ?_
  rw [← Finset.mul_sum]
  have he : 3 * (Real.sqrt (65536 * N * ε) * Real.sqrt (4096 * N)) =
      49152 * N * Real.sqrt ε := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 65536 * N),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 65536),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4096)]
    rw [show Real.sqrt 65536 = 256 from (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr
      (by norm_num),show Real.sqrt 4096 = 64 from
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
    nlinarith [congrArg (fun z => z * Real.sqrt ε) (Real.sq_sqrt hn)]
  rw [← he]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (Real.sum_sqrt_mul_sqrt_le _ (fun j => mass_nonneg (X j))
    (fun j => mul_nonneg (sq_nonneg (w j)) (mass_nonneg (Y j)))).trans ?_
  gcongr

theorem weighted_change (hw : ∀ j, 0 < w j) (hm : ∀ j, ‖M j‖ ≤ 3*w j)
    (hε : 0 ≤ ε) (hn : 0 ≤ N)
    (hx : ∑ j, mass (X j - X' j) ≤ 65536 * N * ε)
    (hy : ∑ j, mass (Y j - Y' j) ≤ 65536 * N * ε)
    (hx' : ∑ j, (w j)^2 * mass (X' j) ≤ 4096 * N)
    (hy' : ∑ j, (w j)^2 * mass (Y j) ≤ 4096 * N) :
    |(∑ j, pair (M j) (X j) (Y j)) - ∑ j, pair (M j) (X' j) (Y' j)| ≤
      98304 * N * Real.sqrt ε := by
  rw [← Finset.sum_sub_distrib]
  simp only [pair_change,Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans ?_
  have hmad (j : J) : ‖(M j)ᴴ‖ ≤ 3*w j := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hm j
  refine (add_le_add (weighted_cross (X := fun j => X j - X' j) hw hm hε hn hx hy')
    (weighted_cross (X := fun j => Y j - Y' j) (M := fun j => (M j)ᴴ) hw hmad hε hn hy hx')).trans_eq ?_
  ring

end sum

end QuantumSwitch.Accuracy.Allocation
