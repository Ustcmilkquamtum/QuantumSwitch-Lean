import QuantumSwitch.Young.Bell.Domain

/-! # The simultaneous row and column cutoff in S3.7 -/

open Matrix QIT Finset
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Young.Bell

def small (n k : ℕ) : Finset YoungDiagram :=
  (shapes n).filter fun μ => μ.rowLen 0 ≤ k ∧ μ.colLen 0 ≤ k

def window (T : Type) [Fintype T] [DecidableEq T] (n k : ℕ) : CMatrix (Domain T n) :=
  ∑ μ ∈ small n k, occupiedPart T n μ

variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem window_le (k : ℕ) : window T n k ≤ 1 := by
  rw [window, ← occupied_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun μ _ _ => occupied_nonneg μ)

theorem window_adjoint (k : ℕ) : (window T n k)ᴴ = window T n k := by
  simp only [window,conjTranspose_sum,occupied_adjoint]

theorem window_square (k : ℕ) : window T n k * window T n k = window T n k := by
  rw [window,Matrix.sum_mul]
  refine sum_congr rfl fun μ hμ => ?_
  rw [Matrix.mul_sum,sum_eq_single_of_mem μ hμ,occupied_square]
  exact fun ν _ hν => occupied_orthogonal (Ne.symm hν)

variable [Nonempty T]

theorem window_reduces (k : ℕ) : Commute (gram T n) (window T n k) := by
  unfold Commute SemiconjBy window
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun μ _ => gram_reduces μ

theorem window_norm (k : ℕ) :
    ‖(gram T n - 1) * window T n k‖ ≤ (k : ℝ) / Fintype.card T := by
  let b := (k : ℝ) / Fintype.card T
  have hb : 0 ≤ b := by unfold b; positivity
  have hl : (-b) • (1 : CMatrix (Domain T n)) ≤ (-b) • window T n k := by
    rw [neg_smul,neg_smul]
    exact neg_le_neg (smul_le_smul_of_nonneg_left (window_le _) hb)
  have hu : b • window T n k ≤ b • (1 : CMatrix (Domain T n)) :=
    smul_le_smul_of_nonneg_left (window_le _) hb
  apply norm_interval
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,window_adjoint,
      show (gram T n)ᴴ = gram T n by rw [gram,conjTranspose_mul,conjTranspose_conjTranspose],
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,(window_reduces k).eq]
  · apply hl.trans
    rw [window,smul_sum,Matrix.mul_sum]
    refine sum_le_sum fun μ hμ => ?_
    rw [Matrix.sub_mul,Matrix.one_mul,le_sub_iff_add_le]
    have he : (-b) • occupiedPart T n μ + occupiedPart T n μ =
        (1 - b) • occupiedPart T n μ := by rw [sub_smul,one_smul,neg_smul,add_comm,sub_eq_add_neg]
    rw [he]
    refine le_trans ?_ (gram_bounds μ).1
    exact smul_le_smul_of_nonneg_right (sub_le_sub_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (mem_filter.mp hμ).2.2) (by positivity)) _) (occupied_nonneg _)
  apply le_trans _ hu
  rw [window,smul_sum,Matrix.mul_sum]
  refine sum_le_sum fun μ hμ => ?_
  rw [Matrix.sub_mul,Matrix.one_mul,sub_le_iff_le_add]
  have he : b • occupiedPart T n μ + occupiedPart T n μ = (1+b) • occupiedPart T n μ :=
    by rw [add_smul,one_smul,add_comm]
  rw [he]
  refine le_trans (gram_bounds μ).2 ?_
  exact smul_le_smul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (mem_filter.mp hμ).2.1) (by positivity)) _) (occupied_nonneg _)

end QuantumSwitch.Young.Bell
