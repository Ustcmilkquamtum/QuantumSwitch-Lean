import Accuracy.Score.Energy
import Accuracy.Score.Prediction

/-!
# Purified success branch and its orthogonal code projection

Rows of V index the reference and the private record. Its columns index
the successful output and the remaining environment. Flattening moves the
successful output next to the reference without measuring either register.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate Kronecker
variable {I Z A : Type} [Fintype I] [DecidableEq I]

def kappa (K : CMatrix I) : CMatrix I := (root I : ℂ)⁻¹ • Kᵀ

def ket (K : CMatrix I) : Matrix (I × I) Unit ℂ :=
  Matrix.of fun ry _ => kappa K ry.1 ry.2

def flat (V : Matrix (I × Z) (I × A) ℂ) : Matrix (I × I) (Z × A) ℂ :=
  Matrix.of fun ry za => V (ry.1,za.1) (ry.2,za.2)

def unrow (v : Matrix Unit (Z × A) ℂ) : Matrix Z A ℂ :=
  Matrix.of fun z a => v () (z,a)

def overlap (K : CMatrix I) (V : Matrix (I × Z) (I × A) ℂ) : Matrix Z A ℂ :=
  unrow ((((code K).trace.re : ℂ)⁻¹) • ((ket K)ᴴ * flat V))

def projection (K : CMatrix I) (V : Matrix (I × Z) (I × A) ℂ) :=
  kappa K ⊗ₖ overlap K V

def projector (K : CMatrix I) : CMatrix (I × I) :=
  (((code K).trace.re : ℂ)⁻¹) • (ket K * (ket K)ᴴ)

omit [DecidableEq I] in
theorem kappa_gram (K : CMatrix I) : kappa K * (kappa K)ᴴ = code K := by
  rw [kappa, conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, code,
    ← real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 2
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card I))

omit [DecidableEq I] in
theorem ket_gram (K : CMatrix I) :
    (ket K)ᴴ * ket K = ((code K).trace.re : ℂ) • (1 : CMatrix Unit) := by
  have ht : ((code K).trace.re : ℂ) = (code K).trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (code_nonneg _).posSemidef.trace_nonneg).2
  ext a b
  rw [ht, ← kappa_gram]
  simp [ket, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    mul_comm]

omit [DecidableEq I] in
theorem projector_adjoint (K : CMatrix I) : (projector K)ᴴ = projector K := by
  simp [projector, conjTranspose_mul]

omit [DecidableEq I] in
theorem projector_square {K : CMatrix I} (hk : 0 < (code K).trace.re) :
    projector K * projector K = projector K := by
  have hn : ((code K).trace.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [projector, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (ket K)ᴴ,
    ket_gram, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, inv_smul_smul₀ hn]

omit [Fintype I] [DecidableEq I] in
theorem flat_sub (V W : Matrix (I × Z) (I × A) ℂ) : flat (V-W) = flat V - flat W := rfl

omit [DecidableEq I] in
theorem flat_projection (K : CMatrix I) (V : Matrix (I × Z) (I × A) ℂ) :
    flat (projection K V) = projector K * flat V := by
  rw [projector, Matrix.smul_mul, Matrix.mul_assoc]
  ext i a
  simp [flat, projection, overlap, unrow, Matrix.mul_apply, ket, mul_left_comm]

variable [Fintype Z] [Fintype A]

omit [DecidableEq I] in
theorem flat_mass (V : Matrix (I × Z) (I × A) ℂ) : mass (flat V) = mass V := by
  rw [mass_abs, mass_abs]
  simp only [Fintype.sum_prod_type, flat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq I] [Fintype Z] in
theorem projection_state (K : CMatrix I) (V : Matrix (I × Z) (I × A) ℂ) :
    projection K V * (projection K V)ᴴ =
      code K ⊗ₖ (overlap K V * (overlap K V)ᴴ) := by
  rw [projection, conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, kappa_gram]

omit [DecidableEq I] in
theorem projection_mass (K : CMatrix I) (V : Matrix (I × Z) (I × A) ℂ) :
    mass (projection K V) = (code K).trace.re * mass (overlap K V) := by
  rw [mass, mass, projection_state, Matrix.trace_kronecker, Complex.mul_re,
    ← (Complex.nonneg_iff.mp (code_nonneg K).posSemidef.trace_nonneg).2, zero_mul, sub_zero]

omit [DecidableEq I] in
theorem projector_mass {K : CMatrix I} (hk : 0 < (code K).trace.re)
    (V : Matrix (I × Z) (I × A) ℂ) :
    mass (projection K V) = (projector K * (flat V * (flat V)ᴴ)).trace.re := by
  rw [← flat_mass, flat_projection, mass, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle, projector_adjoint, ← Matrix.mul_assoc, projector_square hk,
    Matrix.mul_assoc]

theorem gap_mass {K : CMatrix I} (hk : 0 < (code K).trace.re)
    (V : Matrix (I × Z) (I × A) ℂ) :
    mass (V - projection K V) =
      (((1 : CMatrix (I × I)) - projector K) * (flat V * (flat V)ᴴ)).trace.re := by
  let P := (1 : CMatrix (I × I)) - projector K
  have he : Pᴴ = P := by rw [show P = 1 - projector K from rfl, conjTranspose_sub,
    conjTranspose_one, projector_adjoint]
  have hs : P*P = P := by
    unfold P
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, projector_square hk,
      sub_self, sub_zero]
  have h : flat (V - projection K V) = P * flat V := by
    rw [flat_sub, flat_projection, show P = 1 - projector K from rfl,
      Matrix.sub_mul, Matrix.one_mul]
  rw [← flat_mass, h, mass, conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle, he, ← Matrix.mul_assoc, hs, Matrix.mul_assoc]

theorem projection_pythagoras {K : CMatrix I} (hk : 0 < (code K).trace.re)
    (V : Matrix (I × Z) (I × A) ℂ) :
    mass (V - projection K V) + mass (projection K V) = mass V := by
  rw [gap_mass hk, projector_mass hk, ← Complex.add_re, ← Matrix.trace_add,
    ← Matrix.add_mul, sub_add_cancel, Matrix.one_mul, ← flat_mass V]
  rfl

end QuantumSwitch.Accuracy.Score
