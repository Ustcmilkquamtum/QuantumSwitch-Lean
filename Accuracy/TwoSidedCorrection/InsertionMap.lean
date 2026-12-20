import Accuracy.TwoSidedCorrection.ProductBounds

/-!
# The operator between two sender insertions

The map X ↦ E_P[H X H] acts on arbitrary rectangular external operators.
It respects changes that only append or remove an auxiliary register.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Tracial Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {ι α β γ σ r : Type*}
  [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq σ] [DecidableEq r]

omit [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
theorem withPorts_sub (A B : Matrix (ι × β) (ι × α) ℂ) :
    withPorts σ r (A - B) = withPorts σ r A - withPorts σ r B := by
  ext ⟨⟨i,x,s⟩,u⟩ ⟨⟨j,y,t⟩,v⟩
  simp [withPorts, liftU, block, sub_mul]

omit [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
theorem withPorts_smul (A : Matrix (ι × β) (ι × α) ℂ) (z : ℂ) :
    withPorts σ r (z • A) = z • withPorts σ r A := by
  ext ⟨⟨i,x,s⟩,u⟩ ⟨⟨j,y,t⟩,v⟩
  simp [withPorts, liftU, block, mul_assoc]

def spectator (ι : Type*) [DecidableEq ι] (e : Matrix β α ℂ) :=
  (1 : Matrix ι ι ℂ) ⊗ₖ e

omit [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem spectator_adjoint (e : Matrix β α ℂ) : (spectator ι e)ᴴ = spectator ι eᴴ := by
  rw [spectator, spectator, conjTranspose_kronecker, conjTranspose_one]

omit [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
theorem spectator_mul (e : Matrix γ β ℂ) (f : Matrix β α ℂ) :
    spectator ι e * spectator ι f = spectator ι (e * f) := by
  simp only [spectator, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype α] [DecidableEq β] in
theorem spectator_isometry {e : Matrix β α ℂ} (he : eᴴ * e = 1) :
    (spectator ι e)ᴴ * spectator ι e = 1 := by
  rw [spectator_adjoint, spectator_mul, he, spectator, Matrix.one_kronecker_one]

theorem correction_spectator (H : Blocks ι σ) (e : Matrix β α ℂ) :
    correction β r H * withPorts σ r (spectator ι e) =
    withPorts σ r (spectator ι e) * correction α r H := by
  have h : liftH β H * liftU σ (spectator ι e) = liftU σ (spectator ι e) * liftH α H := by
    apply block_ext
    intro i j
    have h₀ (a b : ι) : block (spectator ι e) a b = if a = b then e else 0 := by
      ext x y
      by_cases hab : a = b <;> simp [block, spectator, hab]
    simp only [block_mul, block_liftH, block_liftU, h₀, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    rw [sum_eq_single j]
    · rw [sum_eq_single i]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    · intro k _ hk
      simp [hk]
    · simp
  simp only [correction, withPorts, ← Matrix.mul_kronecker_mul, h]

def insertionMap (χ : Matrix σ r ℂ) (H : Blocks ι σ) (X : Matrix (ι × β) (ι × α) ℂ) :
    Matrix (ι × β) (ι × α) ℂ :=
  (append (ι := ι) (α := β) χ)ᴴ * correction β r H * withPorts σ r X *
    correction α r H * append (ι := ι) (α := α) χ

theorem insertionMap_sub (χ : Matrix σ r ℂ) (H : Blocks ι σ) (X Y : Matrix (ι × β) (ι × α) ℂ) :
    insertionMap χ H (X - Y) = insertionMap χ H X - insertionMap χ H Y := by
  simp only [insertionMap, withPorts_sub, Matrix.mul_sub, Matrix.sub_mul]

theorem insertionMap_right (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (X : Matrix (ι × γ) (ι × β) ℂ) (e : Matrix β α ℂ) :
    insertionMap χ H (X * spectator ι e) = insertionMap χ H X * spectator ι e := by
  rw [insertionMap, ← withPorts_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (withPorts σ r (spectator ι e)), ← correction_spectator,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (withPorts σ r (spectator ι e)),
    withPorts_append, ← Matrix.mul_assoc, insertionMap]

theorem insertionMap_left (χ : Matrix σ r ℂ) (H : Blocks ι σ)
    (X : Matrix (ι × β) (ι × α) ℂ) (e : Matrix γ β ℂ) :
    insertionMap χ H (spectator ι e * X) = spectator ι e * insertionMap χ H X := by
  rw [insertionMap, ← withPorts_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (correction γ r H), correction_spectator, ← Matrix.mul_assoc,
    withPorts_append_adjoint, insertionMap]
  simp only [Matrix.mul_assoc]

namespace ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem insertionMap_norm (X : Matrix (ι × β) (ι × α) ℂ) :
    ‖insertionMap χ H X‖ ≤ 2 * h * ‖X‖ := by
  have hb := opNorm_product (opNorm_product (m.left_single_norm (α := β))
    (withPorts_norm (σ := σ) (r := r) X)) (m.single_norm (α := α))
  rw [mul_right_comm, ← pow_two, Real.sq_sqrt (by linarith [m.h_nonneg])] at hb
  simpa only [insertionMap, Matrix.mul_assoc] using hb

end ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
