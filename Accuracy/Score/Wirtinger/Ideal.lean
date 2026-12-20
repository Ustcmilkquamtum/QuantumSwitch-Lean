import Accuracy.Score.Wirtinger.Functional

/-!
# The finite-dimensional ideal value and centered gradient

These calculations use K as the differentiation variable. In
particular the sign and the k⁻² correction hold at every invertible K.
-/

open Matrix QIT QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {K : CMatrix I}

theorem post {f : CMatrix I → CMatrix I} (hf : DifferentiableAt ℝ f K)
    (P : CMatrix I →L[ℂ] CMatrix I) (H : CMatrix I) :
    D (P ∘ f) K H = P (D f K H) := by
  rw [D_apply, D_apply, ((P.hasFDerivAt.restrictScalars ℝ).comp K hf.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    map_sub, map_smul]

theorem erasure_D (K H : CMatrix I) :
    D (fun A : CMatrix I => 1 - gram A) K H = -D gram K H := by
  have h := (gram_diff K).hasFDerivAt.const_sub (1 : CMatrix I)
  rw [D_apply, h.fderiv, D_apply]
  simp only [_root_.neg_apply, smul_neg, smul_sub]
  abel

def ideal (A : CMatrix I) : CMatrix I := (Fintype.card I : ℂ)⁻¹ • (1 - gram A)ᵀ

theorem ideal_D (hk : IsUnit K) (H : CMatrix I) :
    D ideal K (lift K H) = -(Fintype.card I : ℂ)⁻¹ • Hᵀ := by
  let P : CMatrix I →L[ℂ] CMatrix I := (Fintype.card I : ℂ)⁻¹ •
    (Matrix.transposeLinearEquiv I I ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  change D (P ∘ (fun A => 1 - gram A)) K (lift K H) = _
  rw [post ((gram_diff K).const_sub _) P, erasure_D, gram_lift hk, map_neg, neg_smul]
  rfl

theorem ideal_J [Nonempty I] (hk : IsUnit K) :
    J ideal K = -(1 - 1 / (Fintype.card I : ℂ)^2) := by
  rw [J_center]
  simp only [ideal_D hk, center_smul, Matrix.smul_apply, smul_eq_mul, elementary,
    center_single, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp


theorem gradient (G : CMatrix I) :
    ∑ i, ∑ j, (G * center (elementary i j)).trace • elementary i j = center Gᵀ := by
  have ht : (center G)ᵀ = center Gᵀ := by
    simp [center, scalar, Matrix.trace_transpose]
  rw [← ht, ← elementary_sum (center G)ᵀ]
  simp only [← center_dual, elementary, Matrix.trace_mul_single, MulOpposite.op_one, one_smul,
    Matrix.transpose_apply]

theorem center_traceless [Nonempty I] (G : CMatrix I) : (center G).trace = 0 := by
  rw [center, scalar, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]

end QuantumSwitch.Accuracy.Score.Wirtinger
