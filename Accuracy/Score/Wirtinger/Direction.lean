import Accuracy.Score.Targets

/-!
# Wirtinger directions on the physical success matrix

The differential below is the complex-linear part of the real Fréchet
derivative. We identify its action with the coordinate sum used in
(scoreJ), holding the conjugate entries fixed.
-/

open Matrix QIT QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I]

def elementary (i j : I) : CMatrix I := Matrix.single i j 1

def flat (K : CMatrix I) : Raw I := fun u => K u.1 u.2

omit [Fintype I] [DecidableEq I] in
@[simp] theorem array_flat (K : CMatrix I) : array (flat K) = K := rfl

def entry (i j : I) : CMatrix I →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (i,j)).comp (reshape I).symm.toContinuousLinearMap

@[simp] theorem entry_apply (i j : I) (K : CMatrix I) : entry i j K = K i j := rfl

def adjoint (I : Type) [Fintype I] [DecidableEq I] : CMatrix I →L[ℝ] CMatrix I :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.conjTranspose
    map_add' := Matrix.conjTranspose_add
    map_smul' := by intro c x; simp }

@[simp] theorem adjoint_apply (K : CMatrix I) : adjoint I K = Kᴴ := rfl

omit [Fintype I] [DecidableEq I] in
private theorem decompose (z : ℂ) (H : CMatrix I) :
    z • H = z.re • H + z.im • (Complex.I • H) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← add_mul, Complex.re_add_im]

omit [Fintype I] [DecidableEq I] in
private theorem decompose_i (z : ℂ) (H : CMatrix I) :
    Complex.I • (z • H) = z.re • (Complex.I • H) - z.im • H := by
  rw [decompose z H, smul_add, smul_comm Complex.I z.re, smul_comm Complex.I z.im, smul_smul,
    Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]

def complexPart (A : CMatrix I →L[ℝ] CMatrix I) : CMatrix I →ₗ[ℂ] CMatrix I where
  toFun H := (2:ℂ)⁻¹ • (A H - Complex.I • A (Complex.I • H))
  map_add' H K := by
    simp only [map_add, smul_add, smul_sub]
    abel
  map_smul' z H := by
    simp only [RingHom.id_apply]
    rw [decompose_i, decompose z H, map_add, map_sub, A.map_smul z.re H,
      A.map_smul z.im (Complex.I • H), A.map_smul z.re (Complex.I • H), A.map_smul z.im H]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
      Complex.real_smul]
    linear_combination (2:ℂ)⁻¹ * z.im * (A (Complex.I • H) i j) * Complex.I_sq +
      (2:ℂ)⁻¹ * (A H i j - Complex.I * A (Complex.I • H) i j) * (Complex.re_add_im z)

def D (f : CMatrix I → CMatrix I) (K : CMatrix I) : CMatrix I →ₗ[ℂ] CMatrix I :=
  complexPart (fderiv ℝ f K)

omit [Fintype I] [DecidableEq I] in
theorem D_apply (f : CMatrix I → CMatrix I) (K H : CMatrix I) :
    D f K H = (2:ℂ)⁻¹ • (fderiv ℝ f K H - Complex.I • fderiv ℝ f K (Complex.I • H)) := rfl

theorem elementary_sum (H : CMatrix I) :
    ∑ a, ∑ b, H a b • elementary a b = H := by
  ext i j
  simp [elementary, Matrix.sum_apply, Matrix.single_apply, ite_and]

theorem coordinate {f : CMatrix I → CMatrix I} {K : CMatrix I}
    (hf : DifferentiableAt ℝ f K) (a b i j : I) :
    D f K (elementary a b) i j =
      wir (a,b) (fun x => f (array x) i j) (flat K) := by
  have h := (entry i j).hasFDerivAt.comp (flat K)
    (hf.hasFDerivAt.comp (flat K) (reshape I).hasFDerivAt)
  change _ = wir (a,b) (entry i j ∘ f ∘ reshape I) (flat K)
  rw [wir, h.fderiv, D_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, reshape_single, one_smul, Matrix.smul_apply,
    Matrix.sub_apply, entry_apply, smul_eq_mul, elementary, div_eq_inv_mul]

theorem coordinate_sum {f : CMatrix I → CMatrix I} {K : CMatrix I}
    (hf : DifferentiableAt ℝ f K) (H : CMatrix I) (i j : I) :
    D f K H i j = ∑ a, ∑ b, H a b * wir (a,b) (fun x => f (array x) i j) (flat K) := by
  calc
    _ = D f K (∑ a, ∑ b, H a b • elementary a b) i j := by rw [elementary_sum]
    _ = _ := by
      simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coordinate hf]

end QuantumSwitch.Accuracy.Score.Wirtinger
