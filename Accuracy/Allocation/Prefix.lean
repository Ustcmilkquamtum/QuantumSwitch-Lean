import Accuracy.Allocation.Carry
import Accuracy.Allocation.Late

/-! # The early Bell operator is dominated by a capped test at the cut -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] {r u : ℕ} {Z : CMatrix (Pair I)}

omit [Fintype I] in
theorem site_prefix (X : CMatrix (Letter I)) (p q : Words (r+u) (Letter I)) (i : Fin r) :
    site 1 X (Fin.castAdd u i) p q = if sndWord r u p = sndWord r u q then
      site 1 X i (fstWord r u p) (fstWord r u q) else 0 := by
  have hn (j : Fin u) : Fin.natAdd r j ≠ Fin.castAdd u i := by
    intro h
    have he := congrArg Fin.val h
    simp at he
    omega
  have he : site 1 X (Fin.castAdd u i) p q =
      site 1 X i (fstWord r u p) (fstWord r u q) *
      (1 : CMatrix (Words u (Letter I))) (sndWord r u p) (sndWord r u q) := by
    rw [site,Words.tensor_entry,Fin.prod_univ_add,← power_one,power_entry,site,Words.tensor_entry]
    simp [hn,fstWord]
    exact Or.inl rfl
  rw [he,Matrix.one_apply,mul_ite,mul_one,mul_zero]

theorem over_prefix (Z : CMatrix (Pair I)) (c d : Color) (r u : ℕ) :
    over Z c d (early r u) = extend u (over Z c d (Finset.univ : Finset (Fin r))) := by
  ext p q
  simp only [over,early,Finset.sum_map,component,Matrix.sum_apply,
    Matrix.kroneckerMap_apply,extend,Matrix.of_apply,Fin.castAddEmb_apply,site_prefix,
    mul_ite,mul_zero,← Finset.ite_sum_zero]

structure PrefixTest (Z : CMatrix (Pair I)) (c : Color) where
  test : ∀ r : ℕ, CMatrix (I × Words r (Letter I))
  pos : ∀ r, 0 ≤ test r
  bounded : ∀ r, test r ≤ (3*(1+r/dim I)) • (1 : CMatrix _)
  small : ∀ r, averaged (test r) ≤ (6*(1+r/dim I)*(r/dim I)) • (1 : CMatrix _)
  above : ∀ r, over Z c c (Finset.univ : Finset (Fin r)) ≤ liftX (test r)

variable [Nonempty I] {c : Color}

def prefixTest (hz : ‖Z‖ ≤ 1/2) (c : Color) : PrefixTest Z c where
  test r := (Cap.exists_test Z hz c r).choose
  pos r := (Cap.exists_test Z hz c r).choose_spec.1
  bounded r := (Cap.exists_test Z hz c r).choose_spec.2.1
  small r := (Cap.exists_test Z hz c r).choose_spec.2.2.1
  above r := (Cap.exists_test Z hz c r).choose_spec.2.2.2

namespace PrefixTest
variable (P : PrefixTest Z c) (H : History) (j : H.J)

def atCut := extend (H.u j) (P.test (H.r j))

omit [Nonempty I] in
theorem early_le : over Z c c (H.early j) ≤ liftX (P.atCut H j) := by
  rw [History.early,over_prefix,atCut,← extend_lift]
  exact extend_mono _ (P.above _)

omit [Nonempty I] in
theorem atCut_pos : 0 ≤ P.atCut H j := by
  rw [atCut,extend_eq]
  exact carry_pos _ (P.pos _)

theorem atCut_bound : P.atCut H j ≤ (3 * moment I H j) • (1 : CMatrix _) := by
  rw [atCut,extend_eq]
  refine (carry_bound _ (P.bounded _)).trans ?_
  refine smul_le_smul_of_nonneg_right ?_ zero_le_one
  have hd := dim_pos I
  unfold moment History.m
  gcongr
  omega

omit [Nonempty I] in
theorem atCut_small : averaged (P.atCut H j) ≤
    (6*(1+H.r j/dim I)*(H.r j/dim I)) • (1 : CMatrix _) := by
  rw [atCut,extend_averaged]
  exact carry_bound _ (P.small _)

theorem atCut_norm : ‖P.atCut H j‖ ≤ 3 * moment I H j := by
  let _ : CStarAlgebra (CMatrix (I × H.P I j)) := {}
  refine (CStarAlgebra.norm_le_iff_le_algebraMap _
    (mul_nonneg (by norm_num) (moment_pos I H j).le) (P.atCut_pos H j)).mpr ?_
  rw [Algebra.algebraMap_eq_smul_one]
  exact P.atCut_bound H j

theorem atCut_avg_norm : ‖averaged (P.atCut H j)‖ ≤ 3 * moment I H j := by
  let _ : CStarAlgebra (CMatrix (H.P I j)) := {}
  refine (CStarAlgebra.norm_le_iff_le_algebraMap _
    (mul_nonneg (by norm_num) (moment_pos I H j).le) (averaged_pos (P.atCut_pos H j))).mpr ?_
  rw [Algebra.algebraMap_eq_smul_one]
  exact averaged_bound (P.atCut_bound H j)

end PrefixTest
end QuantumSwitch.Accuracy.Allocation
