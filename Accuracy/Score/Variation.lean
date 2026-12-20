import Accuracy.Score.Reshape

/-! # The Bell term and the scalar correction in a centered variation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] {m : ℕ}

def density (H : Matrix (I × Words m I) B ℂ) (Q : CMatrix B) : CMatrix (I × Words m I) :=
  H * Qᵀ * Hᴴ

def variation (H : Matrix (I × Words m I) B ℂ) (M : CMatrix I) (Q : CMatrix B)
    (i j : I) : CMatrix I :=
  reduction H (∑ t : Fin m, site M (unit i j) t) Q

def signed (H : Matrix (I × Words m I) B ℂ) (M : CMatrix I) (Q : CMatrix B) : ℝ :=
  (∑ i, ∑ j, center (variation H M Q i j) j i).re

omit [Fintype I] [DecidableEq I] in
theorem site_sum {J : Type} (s : Finset J) (M : CMatrix I) (F : J → CMatrix I) (t : Fin m) :
    site M (∑ j ∈ s, F j) t = ∑ j ∈ s, site M (F j) t := by
  ext x y
  simp only [site_entry, Matrix.sum_apply, Finset.sum_mul]

theorem variation_sum (H : Matrix (I × Words m I) B ℂ) (M : CMatrix I) (Q : CMatrix B) :
    (∑ i, ∑ j, variation H M Q i j j i) = (bellInsert M m * density H Q).trace := by
  simp only [variation, reduction_test, bellInsert, Matrix.sum_mul, Matrix.trace_sum, density]

theorem variation_diag (H : Matrix (I × Words m I) B ℂ) (M : CMatrix I) (Q : CMatrix B) :
    ∑ i, variation H M Q i i = reduction H (∑ t : Fin m, site M 1 t) Q := by
  unfold variation
  rw [← reduction_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [← site_sum, show ∑ i : I, unit i i = 1 from Matrix.sum_single_one]

theorem center_sum (d : I → I → CMatrix I) :
    ∑ i, ∑ j, center (d i j) j i =
      (∑ i, ∑ j, d i j j i) - (∑ i, d i i).trace / Fintype.card I := by
  simp only [center, scalar, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.trace_sum, Finset.sum_div]

theorem signed_eq (H : Matrix (I × Words m I) B ℂ) (M : CMatrix I) (Q : CMatrix B) :
    signed H M Q =
      (bellInsert M m * density H Q).trace.re -
      (reduction H (∑ t : Fin m, site M 1 t) Q).trace.re / Fintype.card I := by
  rw [signed, center_sum, variation_sum, variation_diag, Complex.sub_re]
  simp [Complex.div_re, Complex.normSq_natCast]
  field_simp

omit [DecidableEq I] in
theorem density_nonneg (H : Matrix (I × Words m I) B ℂ) {Q : CMatrix B} (hq : 0 ≤ Q) :
    0 ≤ density H Q := (hq.posSemidef.transpose.mul_mul_conjTranspose_same H).nonneg

theorem trace_metric (H : Matrix (I × Words m I) B ℂ) (M : CMatrix I) (Q : CMatrix B) :
    (reduction H (power m M) Q).trace =
      (((1 : CMatrix I) ⊗ₖ power m M) * density H Q).trace :=
  reduction_trace _ _ _

end QuantumSwitch.Accuracy.Score
