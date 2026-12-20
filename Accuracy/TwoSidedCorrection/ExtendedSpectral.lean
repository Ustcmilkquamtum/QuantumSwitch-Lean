import Accuracy.TwoSidedCorrection.OrthogonalSystem
import Accuracy.TwoSidedCorrection.OperatorNorm

/-!
# Real functional calculus with a prescribed value off the support

The correction has a specified action even where the resource has zero
weight. Its norm bound is proved on the full Hilbert space.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {ι α : Type*} [DecidableEq α] {I : Finset ι} {P : ι → Matrix α α ℂ}

def extended (I : Finset ι) (P : ι → Matrix α α ℂ) (f : ι → ℝ) (r : ℝ) :=
  (r : ℂ) • (1 - ∑ i ∈ I, P i) + spectral I P (fun i => (f i : ℂ))

theorem extended_zero (f : ι → ℝ) :
    extended I P f 0 = spectral I P (fun i => (f i : ℂ)) := by
  rw [extended, Complex.ofReal_zero, zero_smul, zero_add]

theorem extended_const (r : ℝ) :
    extended I P (fun _ => r) r = (r : ℂ) • (1 : Matrix α α ℂ) := by
  rw [extended, spectral_const, smul_sub, sub_add_cancel]

theorem extended_one : extended I P (fun _ => 1) 1 = 1 := by
  rw [extended_const, Complex.ofReal_one, one_smul]

theorem extended_scale (a r : ℝ) (f : ι → ℝ) :
    extended I P (fun i => a * f i) (a * r) = (a : ℂ) • extended I P f r := by
  simp only [extended, Complex.ofReal_mul, spectral_scale, smul_add, smul_smul]

theorem extended_sub (r s : ℝ) (f g : ι → ℝ) :
    extended I P (fun i => f i - g i) (r - s) = extended I P f r - extended I P g s := by
  simp only [extended, Complex.ofReal_sub, spectral_sub, sub_smul]
  abel

theorem extended_congr {r s : ℝ} {f g : ι → ℝ} (hf : ∀ i ∈ I, f i = g i) (hr : r = s) :
    extended I P f r = extended I P g s := by
  rw [extended, extended, hr]
  exact congrArg _ (sum_congr rfl fun i hi => by simp only [hf i hi])

namespace OrthogonalSystem

variable [Fintype α] (h : OrthogonalSystem I P)

include h

theorem complement_square :
    (1 - ∑ i ∈ I, P i) * (1 - ∑ i ∈ I, P i) = 1 - ∑ i ∈ I, P i := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h.sum_square,
    sub_self, sub_zero]

theorem complement_left (f : ι → ℂ) :
    (1 - ∑ i ∈ I, P i) * spectral I P f = 0 := by
  have hs : (∑ i ∈ I, P i) = spectral I P (fun _ => 1) := by rw [spectral_const, one_smul]
  rw [Matrix.sub_mul, Matrix.one_mul, hs, h.spectral_mul]
  simp only [one_mul, sub_self]

theorem complement_right (f : ι → ℂ) :
    spectral I P f * (1 - ∑ i ∈ I, P i) = 0 := by
  have hs : (∑ i ∈ I, P i) = spectral I P (fun _ => 1) := by rw [spectral_const, one_smul]
  rw [Matrix.mul_sub, Matrix.mul_one, hs, h.spectral_mul]
  simp only [mul_one, sub_self]

theorem extended_adj (f : ι → ℝ) (r : ℝ) : (extended I P f r)ᴴ = extended I P f r := by
  simp only [extended, conjTranspose_add, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_one, h.sum_adjoint, h.spectral_adjoint, Complex.star_def, Complex.conj_ofReal]

theorem extended_mul (f g : ι → ℝ) (r s : ℝ) :
    extended I P f r * extended I P g s =
      extended I P (fun i => f i * g i) (r * s) := by
  rw [extended, extended, extended, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, h.complement_square, h.complement_left,
    h.complement_right, smul_zero, zero_add, add_zero, smul_smul, h.spectral_mul,
    Complex.ofReal_mul]
  rw [mul_comm (s : ℂ)]

theorem extended_pow (f : ι → ℝ) (r : ℝ) (k : ℕ) :
    extended I P f r ^ k = extended I P (fun i => f i ^ k) (r ^ k) := by
  induction k with
  | zero => simp only [pow_zero, extended_one]
  | succ k ih =>
    rw [pow_succ, ih, h.extended_mul]
    simp only [pow_succ]

theorem extended_nonneg {f : ι → ℝ} {r : ℝ} (hf : ∀ i ∈ I, 0 ≤ f i) (hr : 0 ≤ r) :
    0 ≤ extended I P f r := by
  let A := extended I P (fun i => Real.sqrt (f i)) (Real.sqrt r)
  have hn := (posSemidef_conjTranspose_mul_self A).nonneg
  unfold A at hn
  rw [h.extended_adj, ← pow_two, h.extended_pow] at hn
  rw [extended_congr (g := f) (fun i hi => Real.sq_sqrt (hf i hi)) (Real.sq_sqrt hr)] at hn
  exact hn

theorem extended_norm {f : ι → ℝ} {r M : ℝ} (hf : ∀ i ∈ I, |f i| ≤ M) (hr : |r| ≤ M) :
    ‖extended I P f r‖ ≤ M := by
  let _ : CStarAlgebra (Matrix α α ℂ) := {}
  let A := extended I P f r
  have hM := (abs_nonneg _).trans hr
  have hx : (Aᴴ * A) ≤ algebraMap ℝ (Matrix α α ℂ) (M ^ 2) := by
    apply sub_nonneg.mp
    have he : algebraMap ℝ (Matrix α α ℂ) (M ^ 2) = ((M ^ 2 : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
      rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    unfold A
    rw [he, ← extended_const, h.extended_adj, ← pow_two, h.extended_pow, ← extended_sub]
    exact h.extended_nonneg (fun i hi => sub_nonneg.mpr (sq_le_sq.mpr
      ((hf i hi).trans (le_abs_self _)))) (sub_nonneg.mpr (sq_le_sq.mpr (hr.trans (le_abs_self _))))
  have hh := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg M)
    (posSemidef_conjTranspose_mul_self A).nonneg).mpr hx
  rw [l2_opNorm_conjTranspose_mul_self, ← pow_two] at hh
  exact (sq_le_sq₀ (norm_nonneg _) hM).mp hh

end OrthogonalSystem

end

end QuantumSwitch.Accuracy.TwoSided
