import Accuracy.TwoSidedCorrection.Covariance

/-!
# Lifting the insertion bound to complete sender-receiver registers

These identities connect the matrix expression of (90) to the resource
embedding J and the external operators used by the rotation.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Finset Tracial QIT
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {ι α β γ σ r : Type*}

theorem port_injection {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {e : m → n} (he : Function.Injective e) :
    ‖(1 : Matrix n n ℂ).submatrix id e‖ ≤ 1 := by
  apply opNorm_le_one_of_isometry
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, he.eq_iff, eq_comm]

theorem norm_submatrix_le [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι]
    (X : Matrix β α ℂ) {f : γ → β} {g : ι → α} (hf : Function.Injective f)
    (hg : Function.Injective g) : ‖X.submatrix f g‖ ≤ ‖X‖ := by

  have heq : X.submatrix f g =
      ((1 : Matrix β β ℂ).submatrix id f)ᴴ * X * (1 : Matrix α α ℂ).submatrix id g := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [heq]
  refine (right_contraction (port_injection hg) _).trans (left_contraction ?_ _)
  rw [l2_opNorm_conjTranspose]
  exact port_injection hf

def withPorts (σ r : Type*) [DecidableEq σ] [DecidableEq r] (U : Matrix (ι × β) (ι × α) ℂ) :=
  liftU σ U ⊗ₖ (1 : Matrix r r ℂ)

def correction (α r : Type*) [DecidableEq α] [DecidableEq r] (H : Blocks ι σ) :=
  liftH α H ⊗ₖ (1 : Matrix r r ℂ)

theorem withPorts_adjoint [DecidableEq σ] [DecidableEq r] (U : Matrix (ι × β) (ι × α) ℂ) :
    (withPorts σ r U)ᴴ = withPorts σ r Uᴴ := by
  rw [withPorts, withPorts, conjTranspose_kronecker, conjTranspose_one]
  congr 1
  apply block_ext
  intro i j
  rw [block_adjoint, block_liftU, block_liftU, block_adjoint, conjTranspose_kronecker,
    conjTranspose_one]

theorem withPorts_one [DecidableEq σ] [DecidableEq r] [DecidableEq ι] [DecidableEq α] :
    withPorts σ r (1 : Matrix (ι × α) (ι × α) ℂ) = 1 := by
  have h : liftU σ (1 : Matrix (ι × α) (ι × α) ℂ) = 1 := by
    ext ⟨i,a,s⟩ ⟨j,b,t⟩
    by_cases h : s = t <;> simp [liftU, block, Matrix.one_apply, h]
  rw [withPorts, h, Matrix.one_kronecker_one]

theorem withPorts_mul [Fintype ι] [Fintype β] [Fintype σ] [Fintype r]
    [DecidableEq σ] [DecidableEq r] (U : Matrix (ι × γ) (ι × β) ℂ)
    (V : Matrix (ι × β) (ι × α) ℂ) :
    withPorts σ r U * withPorts σ r V = withPorts σ r (U * V) := by
  have h : liftU σ U * liftU σ V = liftU σ (U * V) := by
    apply block_ext
    intro a b
    simp only [block_mul, block_liftU, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    ext i j
    simp [Matrix.sum_apply, Finset.sum_mul]
  rw [withPorts, withPorts, withPorts, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h]

theorem correction_adjoint [DecidableEq α] [DecidableEq r] (H : Blocks ι σ)
    (hh : ∀ i j, (H i j)ᴴ = H j i) : (correction α r H)ᴴ = correction α r H := by
  rw [correction, conjTranspose_kronecker, conjTranspose_one, liftH_adjoint H hh]

theorem withPorts_append [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] [Fintype r] [DecidableEq ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq r]
    (U : Matrix (ι × β) (ι × α) ℂ) (χ : Matrix σ r ℂ) :
    withPorts σ r U * append (ι := ι) (α := α) χ = append (ι := ι) (α := β) χ * U := by
  ext ⟨⟨i,y,s⟩,t⟩ ⟨j,x⟩
  simp [withPorts, append, liftU, block, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    ite_and, ite_mul, mul_ite, sum_ite_irrel, mul_comm]

theorem append_isometry [Fintype ι] [Fintype α] [Fintype σ] [Fintype r] [DecidableEq ι]
    [DecidableEq α] (χ : Matrix σ r ℂ) (hχ : (χ * χᴴ).trace = 1) :
    (append (ι := ι) (α := α) χ)ᴴ * append (ι := ι) (α := α) χ = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  have h : (∑ s, ∑ t, (starRingEnd ℂ) (χ s t) * χ s t) = 1 := by
    simpa [Matrix.trace, Matrix.mul_apply, mul_comm] using hχ
  by_cases hij : i = j <;> by_cases hxy : x = y <;>
    simp [append, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_and, ite_mul,
      mul_ite, sum_ite_irrel, apply_ite (starRingEnd ℂ), hij, hxy, h] <;> grind

section Norm

variable [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq r]

theorem tensor_right_norm (M : Matrix β α ℂ) : ‖M ⊗ₖ (1 : Matrix r r ℂ)‖ ≤ ‖M‖ := by
  change ‖Matrix.kronecker M (1 : Matrix r r ℂ)‖ ≤ ‖M‖
  rw [matrix_l2_opNorm_kronecker]
  exact mul_le_of_le_one_right (norm_nonneg _) (opNorm_one_le r)

theorem correction_norm (H : Blocks ι σ) : ‖correction α r H‖ ≤ ‖flatten H‖ := by
  let e : ι × α × σ → α × ι × σ := fun p => (p.2.1, p.1, p.2.2)
  have hi : Function.Injective e := by
    rintro ⟨i,x,s⟩ ⟨j,y,t⟩ h
    simp [e] at h
    simp [h.1,h.2.1,h.2.2]
  have he : liftH α H = ((1 : Matrix α α ℂ) ⊗ₖ flatten H).submatrix e e := rfl
  refine (tensor_right_norm _).trans ?_
  rw [he]
  exact (norm_submatrix_le _ hi hi).trans (tensor_one_norm _)

theorem withPorts_norm (U : Matrix (ι × β) (ι × α) ℂ) : ‖withPorts σ r U‖ ≤ ‖U‖ := by
  let f := (Equiv.prodAssoc ι β σ).symm
  let g := (Equiv.prodAssoc ι α σ).symm
  have he : liftU σ U = (U ⊗ₖ (1 : Matrix σ σ ℂ)).submatrix f g := rfl
  refine (tensor_right_norm _).trans ?_
  rw [he]
  exact (norm_submatrix_le _ f.injective g.injective).trans (tensor_right_norm _)

theorem insertion_as_product (H : Blocks ι σ) (U : Matrix (ι × β) (ι × α) ℂ)
    (χ : Matrix σ r ℂ) :
    insertion H U χ = correction β r H *
      (withPorts σ r U * (correction α r H * append χ)) := by
  simp only [insertion, correction, withPorts, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

end Norm

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
