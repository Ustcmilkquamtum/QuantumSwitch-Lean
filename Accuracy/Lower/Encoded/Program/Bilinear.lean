import Accuracy.Lower.Encoded.Program.Family

/-!
# Cross terms of Kraus tests with untouched references
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {X R I : Type} [Fintype X] [Fintype R] [DecidableEq R] [Fintype I]
  (K L : I → CMatrix X) (u v : X × R → ℂ) (M : CMatrix (X × R))

def bilinear : ℂ :=
  ∑ i, overlap (runVec K u i) (M *ᵥ runVec L v i)

theorem bilinear_expand :
    bilinear K L u v M =
      overlap (fun p : I × X × R => runVec K u p.1 p.2)
        (fun p => (M *ᵥ runVec L v p.1) p.2) := by
  conv_rhs => rw [overlap,Fintype.sum_prod_type]
  rfl

theorem bilinear_self : bilinear K K u v M = Frame.test K u v M := rfl

omit [Fintype X] [Fintype R] [DecidableEq R] in
theorem tensor_delta (A B : CMatrix X) (D : CMatrix R) :
    (A-B) ⊗ₖ D = A ⊗ₖ D - B ⊗ₖ D := by
  ext i j
  simp only [Matrix.kroneckerMap_apply,Matrix.sub_apply,sub_mul]

theorem bilinear_diff :
    Frame.test K u v M - Frame.test L u v M =
      bilinear (K-L) K u v M + bilinear L (K-L) u v M := by
  have he (x : X × R → ℂ) (i : I) : runVec (K-L) x i = runVec K x i - runVec L x i := by
    simp only [runVec,Pi.sub_apply,tensor_delta,Matrix.sub_mulVec]
  simp only [Frame.test,bilinear,he,Matrix.mulVec_sub,overlap_sub_left,overlap_sub_right,
    Finset.sum_sub_distrib]
  ring

theorem bilinear_size {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hK : Limited (a^2) K) (hL : Limited (b^2) L)
    (hu : weight u ≤ d) (hv : weight v ≤ d) (hM : Bound 1 M) :
    ‖bilinear K L u v M‖ ≤ a*b*d := by
  rw [bilinear_expand]
  have hf : weight (fun p : I × X × R => runVec K u p.1 p.2) ≤ a^2*d := by
    rw [weight_prod]
    exact (hK.extend u).trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  have hg : weight (fun p : I × X × R => (M *ᵥ runVec L v p.1) p.2) ≤ b^2*d := by
    rw [weight_prod]
    refine le_trans ?_ ((hL.extend v).trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))
    exact Finset.sum_le_sum fun i _ => (hM (runVec L v i)).trans_eq (one_mul _)
  refine (overlap_le hf hg).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha,Real.sqrt_sq hb]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt hd]

theorem test_diff {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hK : Limited (a^2) K) (hL : Limited (a^2) L) (hD : Limited (b^2) (K-L))
    (hu : weight u ≤ d) (hv : weight v ≤ d) (hM : Bound 1 M) :
    ‖Frame.test K u v M - Frame.test L u v M‖ ≤ 2*a*b*d := by
  rw [bilinear_diff]
  refine (norm_add_le _ _).trans ((add_le_add
    (bilinear_size _ _ _ _ _ hb ha hd hD hK hu hv hM)
    (bilinear_size _ _ _ _ _ ha hb hd hL hD hu hv hM)).trans_eq ?_)
  ring

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
