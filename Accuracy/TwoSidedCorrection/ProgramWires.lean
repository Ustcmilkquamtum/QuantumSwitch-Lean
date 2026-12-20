import Accuracy.TwoSidedCorrection.Extension
import Accuracy.TwoSidedCorrection.LocalMoments

/-!
# Identity action on an additional program register

The live target is always the first coordinate. A program is appended
to the other coordinates, so the same isometry and its adjoint can act
on the enlarged space without touching that register.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Finset
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section

variable {ι α β γ L₀ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] [Fintype L₀]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq L₀]

def attach (L₀ : Type) [DecidableEq L₀] (V : Matrix (ι × β) (ι × α) ℂ) :
    Matrix (ι × β × L₀) (ι × α × L₀) ℂ :=
  (V ⊗ₖ (1 : Matrix L₀ L₀ ℂ)).submatrix
    (Equiv.prodAssoc ι β L₀).symm (Equiv.prodAssoc ι α L₀).symm

omit [Fintype ι] [Fintype α] [Fintype β] [Fintype L₀]
    [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
theorem attach_adjoint (V : Matrix (ι × β) (ι × α) ℂ) :
    (attach L₀ V)ᴴ = attach L₀ Vᴴ := by
  simp only [attach, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

omit [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq ι] in
theorem attach_mul (V : Matrix (ι × γ) (ι × β) ℂ) (W : Matrix (ι × β) (ι × α) ℂ) :
    attach L₀ V * attach L₀ W = attach L₀ (V * W) := by
  simp only [attach, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem attach_norm (V : Matrix (ι × β) (ι × α) ℂ) : ‖attach L₀ V‖ ≤ ‖V‖ :=
  (norm_submatrix_le _ (Equiv.prodAssoc ι β L₀).symm.injective
    (Equiv.prodAssoc ι α L₀).symm.injective).trans (tensor_right_norm V)

theorem attach_spectator (V : Matrix (ι × β) (ι × α) ℂ) (v : L₀ → ℂ) :
    attach L₀ V * spectator ι (single α v) = spectator ι (single β v) * V := by
  ext ⟨i,b,u⟩ ⟨j,a⟩
  simp [attach, spectator, single, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite, sum_ite_irrel, mul_comm]

theorem attach_left (V : Matrix (ι × β) (ι × α) ℂ) (v : L₀ → ℂ) :
    (spectator ι (single β v))ᴴ * attach L₀ V = V * (spectator ι (single α v))ᴴ := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, attach_adjoint] using
    congrArg Matrix.conjTranspose (attach_spectator Vᴴ v)

omit [Fintype α] [DecidableEq β] in
theorem attach_isometry {V : Matrix (ι × β) (ι × α) ℂ} (hv : Vᴴ * V = 1) :
    (attach L₀ V)ᴴ * attach L₀ V = 1 := by
  rw [attach_adjoint, attach_mul, hv, attach, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem attach_extension {V : Matrix (ι × β) (ι × α) ℂ} (hv : Vᴴ * V = 1)
    {v : L₀ → ℂ} (h : ∑ a, (starRingEnd ℂ) (v a) * v a = 1) :
    Extension V (attach L₀ V) (single α v) (single β v) :=
  ⟨single_isometry h, single_isometry h, attach_isometry hv, attach_spectator _ _,
    by rw [attach_adjoint, attach_spectator]⟩

def live (V : Matrix (ι × β) ι ℂ) : Matrix (ι × β) (ι × Unit) ℂ := V.submatrix id Prod.fst

def parallel (L₀ : Type) [DecidableEq L₀] (V : Matrix (ι × β) ι ℂ) :
    Matrix (ι × β × L₀) (ι × L₀) ℂ :=
  (V ⊗ₖ (1 : Matrix L₀ L₀ ℂ)).submatrix (Equiv.prodAssoc ι β L₀).symm id

def ket (v : L₀ → ℂ) : Matrix L₀ Unit ℂ := Matrix.of fun x _ => v x

omit [DecidableEq L₀] in
theorem ket_isometry {v : L₀ → ℂ} (h : ∑ a, (starRingEnd ℂ) (v a) * v a = 1) :
    (ket v)ᴴ * ket v = 1 := by
  ext i j
  simp [ket, Matrix.mul_apply, h]

omit [DecidableEq β] in
theorem live_isometry {V : Matrix (ι × β) ι ℂ} (hv : Vᴴ * V = 1) :
    (live V)ᴴ * live V = 1 := by
  have h : Function.Injective (Prod.fst : ι × Unit → ι) :=
    fun _ _ e => Prod.ext e (Subsingleton.elim _ _)
  rw [live, conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    hv, Matrix.submatrix_one _ h]

omit [Fintype β] [DecidableEq ι] [DecidableEq β] in
theorem live_range (V : Matrix (ι × β) ι ℂ) :
    live V * (live V)ᴴ = V * Vᴴ := by
  ext x y
  simp [live, Matrix.mul_apply, Fintype.sum_prod_type]

omit [DecidableEq β] in
theorem parallel_isometry {V : Matrix (ι × β) ι ℂ} (hv : Vᴴ * V = 1) :
    (parallel L₀ V)ᴴ * parallel L₀ V = 1 := by
  rw [parallel, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hv, Matrix.one_mul, Matrix.one_kronecker_one]

theorem parallel_extension {V : Matrix (ι × β) ι ℂ} (hv : Vᴴ * V = 1)
    {v : L₀ → ℂ} (h : ∑ a, (starRingEnd ℂ) (v a) * v a = 1) :
    Extension (live V) (parallel L₀ V) (ket v) (single β v) := by
  refine ⟨ket_isometry h, single_isometry h, parallel_isometry hv, ?_, ?_⟩
  · ext ⟨i,b,u⟩ ⟨j,a⟩
    simp [parallel, live, spectator, single, ket, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, mul_ite, sum_ite_irrel, mul_comm]
  · ext ⟨i,u⟩ ⟨j,b⟩
    simp [parallel, live, spectator, single, ket, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, mul_ite, sum_ite_irrel, mul_comm,
      apply_ite (starRingEnd ℂ)]

end

end QuantumSwitch.Accuracy.TwoSided.Program
