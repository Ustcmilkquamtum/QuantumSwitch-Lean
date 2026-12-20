import Accuracy.TwoSidedCorrection.Auxiliary
import Accuracy.TwoSidedCorrection.BlockMoment

/-!
# Sender and auxiliary wires

The first coordinate is the target, the second the ancillary register and
the third the sender. The receiver is appended only at the last step.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Finset Tracial
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {ι α β σ r : Type*}

def liftH (α : Type*) [DecidableEq α] (H : Blocks ι σ) :
    Matrix (ι × α × σ) (ι × α × σ) ℂ :=
  Matrix.of fun x y => ((1 : Matrix α α ℂ) ⊗ₖ H x.1 y.1) x.2 y.2

def liftU (σ : Type*) [DecidableEq σ] (U : Matrix (ι × β) (ι × α) ℂ) :
    Matrix (ι × β × σ) (ι × α × σ) ℂ :=
  Matrix.of fun x y => ((block U x.1 y.1) ⊗ₖ (1 : Matrix σ σ ℂ)) x.2 y.2

def compress [Fintype σ] (ρ : Matrix σ σ ℂ) (X : Matrix (β × σ) (α × σ) ℂ) :
    Matrix β α ℂ := Matrix.of fun x y => tau ρ (X.submatrix (Prod.mk x) (Prod.mk y))

def expectation [Fintype σ] (ρ : Matrix σ σ ℂ)
    (X : Matrix (ι × β × σ) (ι × α × σ) ℂ) : Matrix (ι × β) (ι × α) ℂ :=
  Matrix.of fun x y => compress ρ (block X x.1 y.1) x.2 y.2

/-- Append the sender-receiver vector represented by its coefficient matrix. -/
def append [DecidableEq ι] [DecidableEq α] (χ : Matrix σ r ℂ) :
    Matrix ((ι × α × σ) × r) (ι × α) ℂ :=
  Matrix.of fun x y => if (x.1.1, x.1.2.1) = y then χ x.1.2.2 x.2 else 0

theorem block_liftH [DecidableEq α] (H : Blocks ι σ) (a b : ι) :
    block (liftH α H) a b = (1 : Matrix α α ℂ) ⊗ₖ H a b := rfl

theorem block_liftU [DecidableEq σ] (U : Matrix (ι × β) (ι × α) ℂ) (a b : ι) :
    block (liftU σ U) a b = (block U a b) ⊗ₖ (1 : Matrix σ σ ℂ) := rfl

theorem liftH_adjoint [DecidableEq α] (H : Blocks ι σ) (hh : ∀ i j, (H i j)ᴴ = H j i) :
    (liftH α H)ᴴ = liftH α H := by
  apply block_ext
  intro i j
  rw [block_adjoint, block_liftH, block_liftH, conjTranspose_kronecker, conjTranspose_one, hh]

theorem liftH_square [Fintype ι] [Fintype σ] [Fintype α] [DecidableEq α] (H : Blocks ι σ) :
    liftH α H * liftH α H = liftH α (square H) := by
  apply block_ext
  intro i j
  simp only [block_mul, block_liftH, ← Matrix.mul_kronecker_mul, Matrix.one_mul, square, blockMul]
  ext x y
  simp [Matrix.sum_apply, Finset.mul_sum]

theorem compress_sum [Fintype σ] {κ : Type*} [Fintype κ]
    (ρ : Matrix σ σ ℂ) (X : κ → Matrix (β × σ) (α × σ) ℂ) :
    compress ρ (∑ i, X i) = ∑ i, compress ρ (X i) := by
  ext a b
  have h : (∑ i, X i).submatrix (Prod.mk a) (Prod.mk b) =
      ∑ i, (X i).submatrix (Prod.mk a) (Prod.mk b) := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
  simp only [compress, Matrix.of_apply, Matrix.sum_apply, h, tau_sum]

theorem compress_tensor [Fintype σ] (ρ : Matrix σ σ ℂ) (A : Matrix β α ℂ)
    (B : Matrix σ σ ℂ) : compress ρ (A ⊗ₖ B) = tau ρ B • A := by
  ext i j
  have h : (A ⊗ₖ B).submatrix (Prod.mk i) (Prod.mk j) = A i j • B := by
    ext x y
    simp
  simp only [compress, Matrix.of_apply, tau, h, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem block_expectation [Fintype σ] (ρ : Matrix σ σ ℂ)
    (X : Matrix (ι × β × σ) (ι × α × σ) ℂ) (a b : ι) :
    block (expectation ρ X) a b = compress ρ (block X a b) := rfl

/-- The effect of tracing out the appended pure resource is exactly the
weighted trace with the possibly singular marginal χχᴴ. -/
theorem append_expectation [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq r]
    (χ : Matrix σ r ℂ) (X : Matrix (ι × β × σ) (ι × α × σ) ℂ) :
    (append χ)ᴴ * (X ⊗ₖ (1 : Matrix r r ℂ)) * append χ = expectation (χ * χᴴ) X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  let M := (block X i j).submatrix (Prod.mk a) (Prod.mk b)
  have ht : expectation (χ * χᴴ) X (i,a) (j,b) = (χᴴ * M * χ).trace := by
    change ((χ * χᴴ) * M).trace = (χᴴ * M * χ).trace
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm χ]
  rw [ht]
  simp [M, append, block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.trace,
    Matrix.one_apply, ite_and, apply_ite (starRingEnd ℂ), ite_mul, mul_ite,
    sum_ite_irrel, Finset.sum_mul]
  exact sum_comm

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
