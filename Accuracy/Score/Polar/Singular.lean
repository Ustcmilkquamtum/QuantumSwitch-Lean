import Accuracy.Score.Polar.Determinant

/-!
# Singular-value expression for the real Hermitian Jacobian

A diagonal real entry contributes one factor. An unordered pair of
off-diagonal entries contributes two real coordinates.
-/

open Matrix QIT Finset
open scoped Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I]

theorem coordinate_product [LinearOrder I] (s : I → ℝ) :
    (∏ i, s i ^ 2) * (∏ i, ∏ j ∈ univ.filter (i < ·), (s i * s j) ^ 2) =
      (∏ i, s i ^ 2) ^ Fintype.card I := by
  let f (i j : I) := if i < j then s i ^ 2 else 1
  let g (i j : I) := if i < j then s j ^ 2 else 1
  let d (i j : I) := if i = j then s i ^ 2 else 1
  have hi (i j : I) : d i j * (f i j * g j i) = s i ^ 2 := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [d,f,g,h,h.ne,not_lt.mpr h.le]
    · simp [d,f,g]
    · simp [d,f,g,h,h.ne',not_lt.mpr h.le]
  have hd (i : I) : ∏ j, d i j = s i ^ 2 := by simp [d]
  have hg : (∏ i, ∏ j, g i j) = ∏ i, ∏ j, g j i := Finset.prod_comm
  have hp (i : I) : (∏ j ∈ univ.filter (i < ·), (s i * s j) ^ 2) =
      (∏ j, f i j) * ∏ j, g i j := by
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [f,g,h,mul_pow]
  calc
    _ = (∏ i, ∏ j, d i j) * ((∏ i, ∏ j, f i j) * (∏ i, ∏ j, g i j)) := by
      simp_rw [hd,hp]
      rw [Finset.prod_mul_distrib]
    _ = ∏ i, ∏ j, d i j * (f i j * g j i) := by
      rw [hg]
      simp only [Finset.prod_mul_distrib]
    _ = _ := by simp only [hi,Finset.prod_const,Finset.card_univ,Finset.prod_pow]

section Matrix
variable [DecidableEq I]

def singular (A : CMatrix I) (i : I) : ℝ :=
  Real.sqrt ((posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues i)

theorem singular_product (A : CMatrix I) : (∏ i, singular A i ^ 2) = ‖A.det‖ ^ 2 := by
  have h := posSemidef_conjTranspose_mul_self A
  have hs (i : I) : singular A i ^ 2 = h.isHermitian.eigenvalues i :=
    Real.sq_sqrt (h.eigenvalues_nonneg _)
  apply Complex.ofReal_injective
  simp_rw [hs]
  rw [Complex.ofReal_prod]
  refine Eq.trans h.isHermitian.det_eq_prod_eigenvalues.symm ?_
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]

end Matrix

theorem singular_jacobian [LinearOrder I] (A : CMatrix I) :
    |(congruence A).det| =
      (∏ i, singular A i ^ 2) *
        (∏ i, ∏ j ∈ univ.filter (i < ·), (singular A i * singular A j) ^ 2) := by
  rw [det_congruence,coordinate_product,singular_product,jac,pow_mul]

end QuantumSwitch.Accuracy.Score.Polar
