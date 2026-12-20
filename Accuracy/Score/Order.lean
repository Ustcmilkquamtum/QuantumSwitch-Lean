import Accuracy.Score.Powers

/-! # Matrix order estimates for finite-dimensional score operators -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {A B : Type}

theorem sub_kron (X Y : CMatrix A) (Z : CMatrix B) :
    (X-Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := by
  ext
  simp [sub_mul]

theorem kron_sub (X : CMatrix A) (Y Z : CMatrix B) :
    X ⊗ₖ (Y-Z) = X ⊗ₖ Y - X ⊗ₖ Z := by
  ext
  simp [mul_sub]

theorem transpose_mono {X Y : CMatrix A} (h : X ≤ Y) : Xᵀ ≤ Yᵀ := by
  rw [Matrix.le_iff, ← Matrix.transpose_sub]
  exact (Matrix.le_iff.mp h).transpose

theorem kron_nonneg [Finite A] [Finite B] {X : CMatrix A} {Y : CMatrix B} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ X ⊗ₖ Y := (hx.posSemidef.kronecker hy.posSemidef).nonneg

theorem kron_mono_left [Finite A] [Finite B] {X Y : CMatrix A} {Z : CMatrix B} (h : X ≤ Y) (hz : 0 ≤ Z) :
    X ⊗ₖ Z ≤ Y ⊗ₖ Z := by
  rw [← sub_nonneg, ← sub_kron]
  exact kron_nonneg (sub_nonneg.mpr h) hz

theorem kron_mono_right [Finite A] [Finite B] {X : CMatrix A} {Y Z : CMatrix B} (hx : 0 ≤ X) (h : Y ≤ Z) :
    X ⊗ₖ Y ≤ X ⊗ₖ Z := by
  rw [← sub_nonneg, ← kron_sub]
  exact kron_nonneg hx (sub_nonneg.mpr h)

variable [Fintype A] [DecidableEq A]

theorem mul_mono_left {X Y Z : CMatrix A} (h : X ≤ Y) (hz : 0 ≤ Z)
    (hx : Commute X Z) (hy : Commute Y Z) : X * Z ≤ Y * Z := by
  rw [← sub_nonneg, ← Matrix.sub_mul]
  exact (hy.sub_left hx).mul_nonneg (sub_nonneg.mpr h) hz

theorem mul_mono_right {X Y Z : CMatrix A} (h : X ≤ Y) (hz : 0 ≤ Z)
    (hx : Commute X Z) (hy : Commute Y Z) : Z * X ≤ Z * Y := by
  rw [← hx.eq, ← hy.eq]
  exact mul_mono_left h hz hx hy

theorem inv_mul {M : CMatrix A} (h : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp h.isUnit)

theorem mul_inv {M : CMatrix A} (h : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp h.isUnit)

theorem inv_bound {M : CMatrix A} {p : ℝ} (hp : 0 < p) (h : p • (1 : CMatrix A) ≤ M) :
    M⁻¹ ≤ p⁻¹ • (1 : CMatrix A) := by
  have hm := positive_definite hp h
  have h' := mul_mono_left h hm.inv.posSemidef.nonneg ((Commute.one_left _).smul_left p)
    (show Commute M M⁻¹ from (mul_inv hm).trans (inv_mul hm).symm)
  rw [Matrix.smul_mul, Matrix.one_mul, mul_inv hm] at h'
  have ht := smul_le_smul_of_nonneg_left h' (inv_nonneg.mpr hp.le)
  rwa [inv_smul_smul₀ hp.ne'] at ht

theorem pair_nonneg {X Y : CMatrix A} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ (X * Y).trace.re := by
  have h := (hy.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt X)).trace_nonneg
  rw [sqrt_adjoint, Matrix.trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self _ hx] at h
  exact (Complex.nonneg_iff.mp h).1

theorem pair_mono {X Y Z : CMatrix A} (h : X ≤ Y) (hz : 0 ≤ Z) :
    (X * Z).trace.re ≤ (Y * Z).trace.re := by
  have he := pair_nonneg (sub_nonneg.mpr h) hz
  rwa [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at he

omit [DecidableEq A] in
theorem sand_mono [Finite B] {X Y : CMatrix A} (h : X ≤ Y) (M : Matrix B A ℂ) :
    M * X * Mᴴ ≤ M * Y * Mᴴ := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same M

omit [DecidableEq A] in
theorem real_trace_smul (X : CMatrix A) (b : ℝ) :
    (b • X).trace.re = b * X.trace.re := by
  rw [← real_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  simp

end QuantumSwitch.Accuracy.Score
