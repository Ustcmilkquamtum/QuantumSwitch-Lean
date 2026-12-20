import Accuracy.Score.Wirtinger.Direction

/-!
# Lifting directions to the physical channel

The lift by the inverse adjoint differentiates the Gram in exactly
the specified direction. Each entry of the lifting field has zero
Wirtinger derivative at every invertible matrix.
-/

open Matrix QIT QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {K : CMatrix I}

def gram (K : CMatrix I) := Kᴴ * K

def lift (K : CMatrix I) : CMatrix I →ₗ[ℂ] CMatrix I :=
  LinearMap.mul ℂ _ (Kᴴ)⁻¹

theorem lift_apply (K H : CMatrix I) : lift K H = (Kᴴ)⁻¹ * H := rfl

theorem lift_id (hk : IsUnit K) (H : CMatrix I) : Kᴴ * lift K H = H :=
  Matrix.mul_nonsing_inv_cancel_left _ _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hk.star)

theorem gram_diff (K : CMatrix I) : DifferentiableAt ℝ gram K :=
  ((adjoint I).differentiableAt.mul differentiableAt_id)

theorem gram_real (K H : CMatrix I) :
    fderiv ℝ gram K H = Kᴴ * H + Hᴴ * K := by
  change fderiv ℝ ((adjoint I : CMatrix I → CMatrix I) * (id : CMatrix I → CMatrix I)) K H = _
  rw [((adjoint I).hasFDerivAt.mul' (hasFDerivAt_id K)).fderiv]
  rfl

theorem gram_lift_real (hk : IsUnit K) (H : CMatrix I) :
    fderiv ℝ gram K (lift K H) = H + Hᴴ := by
  rw [gram_real, lift_id hk, ← Matrix.conjTranspose_conjTranspose K]
  have he := congrArg Matrix.conjTranspose (lift_id hk H)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at he
  simp only [Matrix.conjTranspose_conjTranspose, he]

theorem gram_lift (hk : IsUnit K) (H : CMatrix I) :
    D gram K (lift K H) = H := by
  rw [D_apply, gram_lift_real hk, ← (lift K).map_smul Complex.I H, gram_lift_real hk, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_I, smul_add, smul_smul, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul, neg_one_smul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

theorem anti {F : CMatrix I → CMatrix I} (hF : DifferentiableAt ℂ F Kᴴ) (H : CMatrix I) :
    D (fun A : CMatrix I => F Aᴴ) K H = 0 := by
  have hf := (hF.hasFDerivAt.restrictScalars ℝ).comp K (adjoint I).hasFDerivAt
  change D (F ∘ Matrix.conjTranspose) K H = 0
  rw [D_apply, hf.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    adjoint_apply, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, map_smul,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, sub_self, smul_zero]

theorem inverse_diff (hk : IsUnit K) (B : CMatrix I) :
    DifferentiableAt ℂ (fun X : CMatrix I => X⁻¹ * B) Kᴴ := by
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  exact (differentiableAt_inverse (𝕜 := ℂ) (show IsUnit Kᴴ from hk.star)).mul
    (differentiableAt_const B)

theorem divergence_free (hk : IsUnit K) (B H : CMatrix I) :
    D (fun A : CMatrix I => lift A B) K H = 0 := anti (inverse_diff hk B) H

theorem lift_diff (hk : IsUnit K) (B : CMatrix I) :
    DifferentiableAt ℝ (fun A : CMatrix I => lift A B) K :=
  ((inverse_diff hk B).restrictScalars ℝ).comp K (adjoint I).differentiableAt

theorem coordinate_zero (hk : IsUnit K) (B : CMatrix I) (a b i j : I) :
    wir (a,b) (fun x => lift (array x) B i j) (flat K) = 0 := by
  rw [← coordinate (lift_diff hk B), divergence_free hk]
  rfl

end QuantumSwitch.Accuracy.Score.Wirtinger
