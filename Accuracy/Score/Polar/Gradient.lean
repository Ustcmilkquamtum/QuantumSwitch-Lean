import Accuracy.Score.Polar.Quadratic
import Accuracy.Score.Polar.Cutoff
import Accuracy.Score.MatrixBounds

/-!
# Hermitian gradients and their complex-linear extensions

The Hermitian gradient is characterized by the unnormalised trace pairing.
Both its Hilbert–Schmidt norm and operator norm are controlled by the
operator-norm Lipschitz constant of the scalar cutoff.
-/

open Matrix QIT
open QuantumSwitch.Accuracy.Score.Wirtinger (elementary elementary_sum)
open scoped Matrix.Norms.L2Operator ComplexStarModule ComplexConjugate ComplexOrder ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]

def extension (D : Herm I →L[ℝ] ℝ) : CMatrix I →ₗ[ℂ] ℂ where
  toFun X := (D (ℜ X) : ℂ) + Complex.I * D (ℑ X)
  map_add' X Y := by
    simp only [map_add, Complex.ofReal_add, mul_add]; ring
  map_smul' z X := by
    simp only [RingHom.id_apply, realPart_smul, imaginaryPart_smul, map_sub, map_add, map_smul,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    apply Complex.ext <;> simp

def represent (D : Herm I →L[ℝ] ℝ) : CMatrix I :=
  Matrix.of fun i j => extension D (elementary j i)

theorem pairing (D : Herm I →L[ℝ] ℝ) (X : CMatrix I) :
    (represent D * X).trace = extension D X := by
  conv => rhs; rw [← elementary_sum X]
  simp only [_root_.map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, represent, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem pairing_real (D : Herm I →L[ℝ] ℝ) (H : Herm I) :
    (represent D * H.val).trace = D H := by
  rw [pairing]
  simp [extension]

theorem represent_eq {D : Herm I →L[ℝ] ℝ} {M : CMatrix I}
    (h : ∀ H : Herm I, (M * H.val).trace = D H) : represent D = M := by
  have hh (X : CMatrix I) : (M * X).trace = extension D X := by
    conv => lhs; rw [← realPart_add_I_smul_imaginaryPart X]
    rw [mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, h, h]
    rfl
  ext i j
  change extension D (elementary j i) = _
  rw [← hh, elementary, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]

theorem represent_hermitian (D : Herm I →L[ℝ] ℝ) : (represent D)ᴴ = represent D := by
  symm
  apply represent_eq
  intro H
  have hh : H.valᴴ = H.val := H.property
  rw [Matrix.trace_mul_comm, ← hh, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose,
    pairing_real, Complex.star_def, Complex.conj_ofReal]

def grad (f : Herm I → ℝ) (H : Herm I) := represent (fderiv ℝ f H)

theorem grad_hermitian (f : Herm I → ℝ) (H : Herm I) : (grad f H)ᴴ = grad f H :=
  represent_hermitian _

theorem grad_eval (f : Herm I → ℝ) (H V : Herm I) :
    (grad f H * V.val).trace = fderiv ℝ f H V := pairing_real _ _

theorem grad_continuous {f : Herm I → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (grad f) := by
  have h := hf.continuous_fderiv (by simp)
  apply continuous_matrix
  intro i j
  change Continuous (fun x => (fderiv ℝ f x (ℜ (elementary j i)) : ℂ) +
    Complex.I * fderiv ℝ f x (ℑ (elementary j i)))
  exact (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)))

variable [Nonempty I]

theorem grad_hs (w : Window I) (H : Herm I) :
    ‖grad w.ξ H‖ ^ 2 ≤ ((grad w.ξ H)ᴴ * grad w.ξ H).trace.re ∧
      ((grad w.ξ H)ᴴ * grad w.ξ H).trace.re ≤ 8 * ‖grad w.ξ H‖ := by
  let M := grad w.ξ H
  have hh : Mᴴ = M := grad_hermitian _ _
  have hl := State.norm_le_trace_re_mul_norm_one_of_posSemidef
    (posSemidef_conjTranspose_mul_self M)
  rw [norm_one, mul_one, l2_opNorm_conjTranspose_mul_self, ← sq] at hl
  refine ⟨hl,?_⟩
  let V : Herm I := ⟨M,hh⟩
  have ht : (M * M).trace = fderiv ℝ w.ξ H V := grad_eval w.ξ H V
  change (Mᴴ * M).trace.re ≤ 8 * ‖M‖
  rw [hh, ht, Complex.ofReal_re]
  have hv := (fderiv ℝ w.ξ H).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ w.lip) V
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, show ‖V‖ = ‖M‖ from rfl] using hv)

theorem grad_bound (w : Window I) (H : Herm I) : ‖grad w.ξ H‖ ≤ 8 := by
  have h := grad_hs w H
  nlinarith [h.1.trans h.2]

theorem hs_bound (w : Window I) (H : Herm I) :
    Real.sqrt (((grad w.ξ H)ᴴ * grad w.ξ H).trace.re) ≤ 8 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [(grad_hs w H).2, grad_bound w H]⟩

end QuantumSwitch.Accuracy.Score.Polar
