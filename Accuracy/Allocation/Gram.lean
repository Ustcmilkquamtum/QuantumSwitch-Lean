import Accuracy.Allocation.Cross

/-!
# Gram bound on every subset of erasure sites

The block row sum estimate can be expressed without a choice of
bases for the ranges. We square the sum, use the diagonal bound, and
control each symmetric off-diagonal pair by the three-factor estimate.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {A : Type} [Fintype A] [DecidableEq A] {M N : CMatrix A} {b : ℝ}

theorem cross_order (hm : 0 ≤ M) (hn : 0 ≤ N) (hb : 0 < b)
    (h : M * N * M ≤ b^2 • M) :
    M * N + N * M ≤ b • (M + N) := by
  have he := (hn.posSemidef.mul_mul_conjTranspose_same (M - b • (1 : CMatrix A))).nonneg
  rw [Matrix.conjTranspose_sub,hm.posSemidef.isHermitian.eq,
    Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_one,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,smul_sub] at he
  have hw : b • (M * N + N * M) ≤ M * N * M + b^2 • N := by
    rw [← sub_nonneg,smul_add,sq,mul_smul]
    convert he using 1
    abel
  have ht := smul_le_smul_of_nonneg_left (hw.trans (add_le_add h le_rfl)) (inv_nonneg.mpr hb.le)
  rwa [← smul_add,sq,mul_smul,inv_smul_smul₀ hb.ne',inv_smul_smul₀ hb.ne'] at ht

theorem norm_of_square (hm : 0 ≤ M) (hb : 0 ≤ b) (h : M * M ≤ b • M) :
    ‖M‖ ≤ b := by
  let _ : CStarAlgebra (CMatrix A) := {}
  have ht : M ≤ ‖M‖ • (1 : CMatrix A) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact IsSelfAdjoint.le_algebraMap_norm_self _ hm.posSemidef.isHermitian
  have hu := h.trans (smul_le_smul_of_nonneg_left ht hb)
  rw [smul_smul,← Algebra.algebraMap_eq_smul_one] at hu
  have hw := (CStarAlgebra.norm_le_iff_le_algebraMap _ (mul_nonneg hb (norm_nonneg M))
    (posSemidef_conjTranspose_mul_self M).nonneg).mpr (by rw [hm.posSemidef.isHermitian.eq]; exact hu)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hw
  nlinarith [norm_nonneg M]

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {m : ℕ}
  {Z : CMatrix (Pair I)}

theorem dim_pos (I : Type) [Fintype I] [Nonempty I] : 0 < dim I :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem two_sites (hz : ‖Z‖ ≤ 1/2) (c : Color) (i j : Fin m) :
    component Z c c i * component Z c c j + component Z c c j * component Z c c i ≤
      (2 / dim I) • (component Z c c i + component Z c c j) +
      if i = j then (4 : ℝ) • component Z c c i else 0 := by
  have hd := dim_pos I
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hs := component_sq hz c i
    refine (add_le_add hs hs).trans ?_
    rw [← add_smul,show (2:ℝ)+2 = 4 by norm_num]
    exact le_add_of_nonneg_left (smul_nonneg (by positivity)
      (add_nonneg (component_nonneg _ _ _) (component_nonneg _ _ _)))
  · rw [ite_eq_right h,add_zero]
    exact cross_order (component_nonneg _ _ _) (component_nonneg _ _ _) (by positivity)
      (component_triple hz c h)

theorem gram_bound (hz : ‖Z‖ ≤ 1/2) (c : Color) (s : Finset (Fin m)) :
    ‖over Z c c s‖ ≤ 2 * (1 + m / dim I) := by
  have hd := dim_pos I
  have hb := Finset.sum_le_sum (s := s) fun i _ =>
    Finset.sum_le_sum (s := s) fun j _ => two_sites hz c i j
  have hs := over_nonneg Z c s
  let X := over Z c c s
  have hh : X*X + X*X ≤ (2 / dim I) • ((s.card:ℝ) • X + (s.card:ℝ) • X) + (4:ℝ) • X := by
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum,Finset.sum_const, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.inter_self] at hb
    simp only [X,over,Nat.cast_smul_eq_nsmul]
    exact hb
  have he : X*X ≤ (2 * (1 + s.card / dim I)) • X := by
    have hw := smul_le_smul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1/2)
    rw [← two_smul ℝ,← add_smul,smul_smul,smul_smul,← add_smul,smul_smul,
      show (1:ℝ)/2 * 2 = 1 by norm_num,one_smul] at hw
    convert hw using 2
    ring
  refine (norm_of_square hs (by positivity) he).trans ?_
  have hm : (s.card : ℝ) ≤ m := by exact_mod_cast (show s.card ≤ m by simpa using s.card_le_univ)
  gcongr

end QuantumSwitch.Accuracy.Allocation
