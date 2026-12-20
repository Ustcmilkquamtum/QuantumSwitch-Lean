import Accuracy.TwoSidedCorrection.Auxiliary
import Accuracy.TwoSidedCorrection.TensorGram

/-!
# Contracting the six permutations with arbitrary ancillary blocks

We reduce all six terms to concrete rectangular operators. In particular
the reverse cycle has the product order U_{fe}ᴴ U_{ae} for each summand.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Finset Tracial
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β]

def contract (T : Tensor3 ι) (U : Matrix (ι × β) (ι × α) ℂ) : Matrix (ι × α) (ι × α) ℂ :=
  Matrix.of fun x y => (∑ c, ∑ e, ∑ b, ∑ k, T x.1 c e b k y.1 •
    ((block U c b)ᴴ * block U k e)) x.2 y.2

def blockTrace (U : Matrix (ι × β) (ι × α) ℂ) : Matrix β α ℂ :=
  ∑ c, block U c c

def columnEnergy (U : Matrix (ι × β) (ι × α) ℂ) : Matrix α α ℂ :=
  ∑ c, ∑ e, (block U c e)ᴴ * block U c e

def diagonal (ι : Type*) [DecidableEq ι] (M : Matrix β α ℂ) := (1 : Matrix ι ι ℂ) ⊗ₖ M

omit [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
theorem block_sum {κ : Type*} [Fintype κ] (X : κ → Matrix (ι × β) (ι × α) ℂ) (i j : ι) :
    block (∑ k, X k) i j = ∑ k, block (X k) i j := by
  ext x y
  simp only [block, Matrix.submatrix_apply, Matrix.sum_apply]

omit [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem block_diagonal (M : Matrix β α ℂ) (i j : ι) :
    block (diagonal ι M) i j = if j = i then M else 0 := by
  ext x y
  by_cases h : j = i <;> simp [block, diagonal, h, Ne.symm]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem block_leftTrace (M : Matrix α β ℂ) (U : Matrix (ι × β) (ι × α) ℂ) (a f : ι) :
    block (diagonal ι M * U) a f = M * block U a f := by
  rw [block_mul, sum_eq_single a]
  · simp only [block_diagonal, ↓reduceIte]
  · intro j _ hj
    simp [block_diagonal, hj]
  · simp

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem block_rightTrace (M : Matrix β α ℂ) (U : Matrix (ι × β) (ι × α) ℂ) (a f : ι) :
    block (Uᴴ * diagonal ι M) a f = (block U f a)ᴴ * M := by
  rw [block_mul, sum_eq_single f]
  · simp only [block_diagonal, ↓reduceIte, block_adjoint]
  · intro j _ hj
    simp [block_diagonal, Ne.symm hj]
  · simp

omit [Fintype α] [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
theorem block_contract (T : Tensor3 ι) (U : Matrix (ι × β) (ι × α) ℂ) (a f : ι) :
    block (contract T U) a f = ∑ c, ∑ e, ∑ b, ∑ k, T a c e b k f •
      ((block U c b)ᴴ * block U k e) := rfl

omit [Fintype α] [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
theorem column_energy_eq (U : Matrix (ι × β) (ι × α) ℂ) :
    columnEnergy U = ∑ e, (column U e)ᴴ * column U e := by
  unfold columnEnergy
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  ext x y
  simp only [column, block, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    conjTranspose_apply, Matrix.submatrix_apply, id_eq]

omit [Fintype α] [DecidableEq α] in
theorem contract_model (u v : Fin 3 → ℂ) (U : Matrix (ι × β) (ι × α) ℂ) :
    contract (model u v) U =
       u 0 • (Uᴴ * U) +
       u 1 • diagonal ι ((blockTrace U)ᴴ * blockTrace U) +
       u 2 • (∑ e, (stack U e)ᴴ * swap * stack U e) +
       v 0 • (diagonal ι (blockTrace U)ᴴ * U) +
       v 1 • (Uᴴ * diagonal ι (blockTrace U)) +
       v 2 • diagonal ι (columnEnergy U) := by
  have hadd (X Y : Matrix (ι × α) (ι × α) ℂ) (a f : ι) :
      block (X + Y) a f = block X a f + block Y a f := rfl
  have hsmul (t : ℂ) (X : Matrix (ι × α) (ι × α) ℂ) (a f : ι) :
      block (t • X) a f = t • block X a f := rfl
  apply block_ext
  intro a f
  simp only [hadd, hsmul, block_sum, block_contract, block_diagonal, block_leftTrace,
    block_rightTrace, reverse_column_block]
  simp only [block_mul, block_adjoint]
  have hs : (blockTrace U)ᴴ * blockTrace U =
      ∑ c, ∑ e, (block U c c)ᴴ * block U e e := by
    rw [blockTrace, Matrix.conjTranspose_sum, Matrix.sum_mul]
    simp only [Matrix.mul_sum]
  rw [hs]
  by_cases h : f = a <;>
    simp [model, add_smul, sum_add_distrib, ite_and, ite_smul, h,
      blockTrace, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
      columnEnergy, Finset.smul_sum]

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
