import Accuracy.TwoSidedCorrection.OperatorNorm
import QIT.Util.Matrix.KroneckerNorm

/-!
# Auxiliary block matrices for (90)

Input and output ancillary spaces need not have equal dimensions. A
column embedding and a swap of two target factors implement the reverse
cycle. This gives the bound d by the triangle inequality over the columns.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix QIT Finset
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {ι α β γ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def block (U : Matrix (ι × β) (ι × α) ℂ) (i j : ι) : Matrix β α ℂ :=
  U.submatrix (Prod.mk i) (Prod.mk j)

def column (U : Matrix (ι × β) (ι × α) ℂ) (j : ι) : Matrix (ι × β) α ℂ :=
  U.submatrix id (Prod.mk j)

def port (α : Type*) [DecidableEq α] (i : ι) : Matrix (ι × α) α ℂ :=
  (1 : Matrix (ι × α) (ι × α) ℂ).submatrix id (Prod.mk i)

omit [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
theorem block_ext {X Y : Matrix (ι × β) (ι × α) ℂ}
    (h : ∀ i j, block X i j = block Y i j) : X = Y := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (h i j) x) y

omit [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
theorem block_adjoint (U : Matrix (ι × β) (ι × α) ℂ) (i j : ι) :
    block Uᴴ i j = (block U j i)ᴴ := by
  rfl

omit [Fintype α] [Fintype γ] [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem block_mul (U : Matrix (ι × γ) (ι × β) ℂ) (V : Matrix (ι × β) (ι × α) ℂ)
    (i j : ι) : block (U * V) i j = ∑ k, block U i k * block V k j := by
  ext x y
  simp only [block, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]

omit [Fintype β] [DecidableEq β] in
theorem apply_port (U : Matrix (ι × β) (ι × α) ℂ) (j : ι) : U * port α j = column U j := by
  ext x y
  simp [column, port, Matrix.mul_apply, Matrix.one_apply]

omit [Fintype α] [DecidableEq α] in
theorem port_apply (A : Matrix (ι × β) α ℂ) (i : ι) :
    (port β i)ᴴ * A = A.submatrix (Prod.mk i) id := by
  ext x y
  simp [port, Matrix.mul_apply, Matrix.one_apply]

theorem port_isometry (i : ι) : (port α i)ᴴ * port α i = 1 := by
  rw [port_apply]
  ext x y
  simp [port, Matrix.one_apply]

theorem port_resolution : ∑ i : ι, port α i * (port α i)ᴴ = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [port, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, ite_and, sum_ite_irrel]

omit [DecidableEq β] in
theorem column_contraction {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) (j : ι) :
    ‖column U j‖ ≤ 1 := by
  rw [← apply_port]
  exact (left_contraction hu _).trans (opNorm_le_one_of_isometry (port_isometry _))

theorem block_contraction {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) (i j : ι) :
    ‖block U i j‖ ≤ 1 := by
  have hi : ‖(port β i)ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact opNorm_le_one_of_isometry (port_isometry _)
  have h := (left_contraction hi (column U j)).trans (column_contraction hu j)
  rw [port_apply] at h
  exact h

theorem norm_le_sum_blocks (X : Matrix (ι × β) (ι × α) ℂ) :
    ‖X‖ ≤ ∑ i, ∑ j, ‖block X i j‖ := by
  have h : X = ∑ i, ∑ j, port β i * block X i j * (port α j)ᴴ := by
    have hb (i j : ι) : block X i j = (port β i)ᴴ * (X * port α j) := by
      rw [apply_port, port_apply]
      rfl
    have he (i j : ι) : port β i * block X i j * (port α j)ᴴ =
        port β i * (port β i)ᴴ * X * (port α j * (port α j)ᴴ) := by
      simp only [hb, Matrix.mul_assoc]
    simp only [he, ← Matrix.mul_sum, ← Matrix.sum_mul, port_resolution,
      Matrix.one_mul, Matrix.mul_one]
  conv_lhs => rw [h]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  have hj : ‖(port α j)ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]
    exact opNorm_le_one_of_isometry (port_isometry _)
  exact (right_contraction hj _).trans
    (left_contraction (opNorm_le_one_of_isometry (port_isometry _)) _)

/-- Adding an independent target factor leaves a contraction contractive. -/
theorem tensor_one_norm (M : Matrix β α ℂ) :
    ‖(1 : Matrix ι ι ℂ) ⊗ₖ M‖ ≤ ‖M‖ := by
  change ‖Matrix.kronecker (1 : Matrix ι ι ℂ) M‖ ≤ ‖M‖
  rw [matrix_l2_opNorm_kronecker]
  exact mul_le_of_le_one_left (norm_nonneg _) (opNorm_one_le ι)

def swapIndex (p : ι × ι × β) : ι × ι × β := (p.2.1, p.1, p.2.2)

def swap : Matrix (ι × ι × β) (ι × ι × β) ℂ :=
  (1 : Matrix (ι × ι × β) (ι × ι × β) ℂ).submatrix swapIndex id

omit [Fintype α] [DecidableEq α] in
theorem swap_apply (X : Matrix (ι × ι × β) α ℂ) :
    swap * X = X.submatrix swapIndex id := by
  ext x y
  simp [swap, Matrix.mul_apply, Matrix.one_apply]

theorem swap_isometry : (swap (ι := ι) (β := β))ᴴ * swap = 1 := by
  have hs : (swap (ι := ι) (β := β))ᴴ = swap := by
    ext ⟨i,j,x⟩ ⟨k,l,y⟩
    simp [swap, swapIndex, Matrix.one_apply, eq_comm, and_left_comm]
  rw [hs, swap_apply]
  rfl

def stack (U : Matrix (ι × β) (ι × α) ℂ) (e : ι) := (1 : Matrix ι ι ℂ) ⊗ₖ column U e

omit [Fintype α] [DecidableEq α] in
theorem reverse_column_block (U : Matrix (ι × β) (ι × α) ℂ) (e a f : ι) :
    block ((stack U e)ᴴ * swap * stack U e) a f = (block U f e)ᴴ * block U a e := by
  rw [Matrix.mul_assoc, swap_apply]
  ext x y
  simp [block, stack, column, swapIndex, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    sum_ite_irrel, apply_ite (starRingEnd ℂ), ite_mul]

theorem reverse_bound {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖∑ e, (stack U e)ᴴ * swap * stack U e‖ ≤ (Fintype.card ι : ℝ) := by
  have h (e : ι) : ‖(stack U e)ᴴ * swap * stack U e‖ ≤ 1 := by
    have he : ‖stack U e‖ ≤ 1 := (tensor_one_norm _).trans (column_contraction hu e)
    exact (compressed_opNorm_le he _).trans (opNorm_le_one_of_isometry swap_isometry)
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := univ) fun i _ => h i)

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
