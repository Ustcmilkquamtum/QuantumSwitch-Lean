import Accuracy.Allocation.Cap.Theorem
import Accuracy.Allocation.Physical.Marks

/-! # Carrying a stopped test past the untouched private suffix -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {A B D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D]

def carry (e : B × D ≃ A) (X : CMatrix B) : CMatrix A :=
  (X ⊗ₖ (1 : CMatrix D)).submatrix e.symm e.symm

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem carry_mono (e : B × D ≃ A) {X Y : CMatrix B} (h : X ≤ Y) :
    carry e X ≤ carry e Y := by
  rw [← sub_nonneg]
  exact ((sub_nonneg.mpr (kron_mono_left h (show 0 ≤ (1:CMatrix D) from zero_le_one))).posSemidef.submatrix e.symm).nonneg

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem carry_pos (e : B × D ≃ A) {X : CMatrix B} (h : 0 ≤ X) :
    0 ≤ carry e X :=
  ((kron_nonneg h (show 0 ≤ (1:CMatrix D) from zero_le_one)).posSemidef.submatrix _).nonneg

omit [Fintype A] in
theorem carry_bound (e : B × D ≃ A) {X : CMatrix B} {w : ℝ}
    (h : X ≤ w • (1 : CMatrix B)) : carry e X ≤ w • (1 : CMatrix A) := by
  refine (carry_mono e h).trans_eq ?_
  rw [carry,← real_smul,Matrix.smul_kronecker,Matrix.one_kronecker_one,
    Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,Matrix.submatrix_one_equiv,real_smul]

variable {I : Type} [Fintype I] [DecidableEq I] {r u : ℕ}

def split (A I : Type) (r u : ℕ) :
    (A × Words r (Letter I)) × Words u (Letter I) ≃ A × Words (r+u) (Letter I) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl A).prodCongr (Physical.joinEquiv _ _ _))

omit [Fintype A] [DecidableEq A] [Fintype I] in
theorem extend_eq (u : ℕ) (X : CMatrix (A × Words r (Letter I))) :
    extend u X = carry (split A I r u) X := by
  ext p q
  simp only [extend,Matrix.of_apply,carry,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply,mul_ite,mul_one,mul_zero]
  rfl

omit [DecidableEq A] in
theorem extend_mono (u : ℕ) {X Y : CMatrix (A × Words r (Letter I))} (h : X ≤ Y) :
    extend u X ≤ extend u Y := by
  rw [extend_eq,extend_eq]
  exact carry_mono _ h

omit [Fintype I] in
theorem extend_lift (u : ℕ) (X : CMatrix (I × Words r (Letter I))) :
    extend u (liftX X) = liftX (extend u X) := by
  ext p q
  simp only [extend,liftX,Matrix.of_apply]
  split_ifs <;> rfl

theorem extend_averaged (u : ℕ) (X : CMatrix (I × Words r (Letter I))) :
    averaged (extend u X) = carry (Physical.joinEquiv r u (Letter I)) (averaged X) := by
  ext p q
  simp only [averaged,Matrix.smul_apply,partialTraceA,extend,Matrix.of_apply,
    carry,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
    smul_eq_mul,mul_ite,mul_one,mul_zero,← Finset.ite_sum_zero]
  rfl

theorem averaged_bound [Nonempty I] {X : CMatrix (I × A)} {w : ℝ}
    (h : X ≤ w • (1 : CMatrix _)) : averaged X ≤ w • (1 : CMatrix _) := by
  refine (Cap.averaged_mono h).trans_eq ?_
  rw [Cap.averaged_smul]
  congr 1
  ext p q
  have hI : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [averaged,partialTraceA,Matrix.one_apply,hI]

omit [DecidableEq A] [DecidableEq I] in
theorem averaged_pos {X : CMatrix (I × A)} (h : 0 ≤ X) : 0 ≤ averaged X := by
  have he := Cap.averaged_mono h
  have h0 : averaged (0:CMatrix (I × A)) = 0 := by ext; simp [averaged,partialTraceA]
  rwa [h0] at he

end QuantumSwitch.Accuracy.Allocation
