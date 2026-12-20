import Accuracy.Score.Polar.Space
import QuantumSwitch.Gaussian.Density

/-!
# Hermitian coordinates of the circular Gaussian

A standard complex matrix, separated into its real and imaginary
Hermitian components, gives two copies of the desired quadratic weight.
The fixed numerical parameter in the exponent is 1024.
-/

open Matrix QIT MeasureTheory QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator ComplexStarModule ComplexConjugate ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I]

def energy (H : Herm I) := (H.val * H.val).trace.re

def rate (I : Type) [Fintype I] : ℝ := 1024 * (Fintype.card I : ℝ)

def bell (H : Herm I) : ℝ := Real.exp (-(rate I * energy H))

omit [DecidableEq I] in
theorem bell_pos (H : Herm I) : 0 < bell H := Real.exp_pos _

def incl (I : Type) [Fintype I] [DecidableEq I] : Herm I →L[ℝ] CMatrix I :=
  (selfAdjoint.submodule ℝ (CMatrix I)).subtype.toContinuousLinearMap

def tr (I : Type) [Fintype I] [DecidableEq I] : CMatrix I →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceLinearMap I ℝ ℂ).toContinuousLinearMap

theorem energy_smooth (I : Type) [Fintype I] [DecidableEq I] :
    ContDiff ℝ ∞ (energy (I := I)) :=
  (tr I).contDiff.comp ((incl I).contDiff.mul (incl I).contDiff)

theorem bell_smooth (I : Type) [Fintype I] [DecidableEq I] :
    ContDiff ℝ ∞ (bell (I := I)) :=
  (contDiff_const.mul (energy_smooth I)).neg.exp

omit [DecidableEq I] in
theorem split_energy (H G : Herm I) :
    let X := H.val + Complex.I • G.val
    (Xᴴ * X).trace.re = energy H + energy G := by
  have hh : H.valᴴ = H.val := H.property
  have hg : G.valᴴ = G.val := G.property
  dsimp only
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hh, hg, Complex.star_def,
    Complex.conj_I, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I,
    neg_neg, one_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_mul_comm G.val H.val, neg_smul, add_assoc, ← add_assoc
      (Complex.I • (H.val * G.val).trace), add_neg_cancel, zero_add, Complex.add_re]
  rfl

omit [DecidableEq I] in
theorem matrix_energy (x : Raw I) :
    ((array x)ᴴ * array x).trace.re = ∑ p, ‖x p‖^2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_mul', Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re,
    array, Matrix.of_apply]

variable [Nonempty I]

def separate (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Raw I ≃ₗ[ℝ] (Herm I × Herm I) :=
  ((reshape I).toLinearEquiv.trans (matrixSplit I)).trans
    (LinearEquiv.smulOfNeZero ℝ _ (σ I) (σ_pos I).ne')

def sample (x : Raw I) := (separate I x).1

theorem sample_continuous (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Continuous (sample (I := I)) :=
  (separate I).toContinuousLinearEquiv.continuous.fst

theorem sample_norm (x : Raw I) : ‖sample x‖ ≤ σ I * ‖array x‖ := by
  change ‖σ I • ℜ (array x)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (σ_pos I).le]
  exact mul_le_mul_of_nonneg_left (realPart.norm_le _) (σ_pos I).le

theorem sample_tail (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (standard (I × I)).real {x | 1/4 < ‖sample x‖} ≤ 1/2 := by
  refine (measureReal_mono ?_).trans (gaussian_tail I)
  intro x hx
  have hh := (show 1/4 < ‖sample x‖ from hx).trans_le (sample_norm x)
  rw [σ, lt_inv_mul_iff₀ (by have := root_pos I; positivity)] at hh
  change 8 * root I < ‖array x‖
  linarith

theorem energy_scale (H : Herm I) : rate I * energy (σ I • H) = energy H := by
  have hp : rate I * σ I ^ 2 = 1 := by
    have hr := root_pos I
    rw [rate, σ, inv_pow, mul_pow, show (root I)^2 = (Fintype.card I : ℝ)
      from Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  change rate I * (((σ I • H.val) * (σ I • H.val)).trace.re) = _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, Matrix.trace_smul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero,
    ← mul_assoc, hp, one_mul]
  rfl

theorem density_separate (x : Raw I) :
    Gaussian.density x = (Real.pi⁻¹) ^ Fintype.card (I × I) *
      (bell (separate I x).1 * bell (separate I x).2) := by
  let X := array x
  have h := split_energy (ℜ X) (ℑ X)
  dsimp only at h
  rw [realPart_add_I_smul_imaginaryPart, matrix_energy] at h
  change Gaussian.density x = _ * (bell (σ I • ℜ X) * bell (σ I • ℑ X))
  simp only [Gaussian.density, h, bell, energy_scale, neg_add, Real.exp_add]

end QuantumSwitch.Accuracy.Score.Polar
