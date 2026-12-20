import QuantumSwitch.Young.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Transferring a bound from visible eigenvalues -/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Young

variable {E F : Type} [Fintype E] [DecidableEq E]

theorem le_of_eigen {A : Matrix E E ℂ} (h : A.IsHermitian) (b : ℝ)
    (hb : ∀ (t : ℝ) (v : E → ℂ), v ≠ 0 → A *ᵥ v = t • v → t ≤ b) :
    A ≤ b • (1 : Matrix E E ℂ) := by
  have hp : (b • (1 : Matrix E E ℂ) - A).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial b,
      conjTranspose_one, h.eq]
  rw [Matrix.le_iff, hp.posSemidef_iff_eigenvalues_nonneg]
  intro i
  let v : E → ℂ := hp.eigenvectorBasis i
  have hv : v ≠ 0 := fun e => hp.eigenvectorBasis.orthonormal.ne_zero i
    (WithLp.ofLp_injective 2 e)
  have he : (b • (1 : Matrix E E ℂ) - A) *ᵥ v = hp.eigenvalues i • v :=
    hp.mulVec_eigenvectorBasis i
  rw [sub_mulVec, smul_mulVec, one_mulVec] at he
  have he' : A *ᵥ v = (b - hp.eigenvalues i) • v := by
    rw [sub_smul, ← he, sub_sub_cancel]
  change 0 ≤ hp.eigenvalues i
  linarith only [hb _ v hv he']

theorem norm_of_pos_le {A : Matrix E E ℂ} (h : A.PosSemidef) {b : ℝ}
    (hb : 0 ≤ b) (hA : A ≤ b • (1 : Matrix E E ℂ)) : ‖A‖ ≤ b := by
  rw [CStarAlgebra.norm_le_iff_le_algebraMap A hb h.nonneg, Algebra.algebraMap_eq_smul_one]
  exact hA

/-- On vectors seen by D the operators A and B agree. If a shift of B
has an inverse commuting with A, D kills the eigenvectors of A at that shift. -/
theorem invisible {A B R : Matrix E E ℂ} {D : Matrix F E ℂ}
    (h : D * A = D * B) (hr : Commute R A) {t : ℝ}
    (hinv : (t • (1 : Matrix E E ℂ) - B) * R = 1)
    {v : E → ℂ} (hv : A *ᵥ v = t • v) : D *ᵥ v = 0 := by
  have hd : D = D * (t • (1 : Matrix E E ℂ) - A) * R := by
    rw [Matrix.mul_sub, h, ← Matrix.mul_sub, Matrix.mul_assoc, hinv, Matrix.mul_one]
  have hz : (t • (1 : Matrix E E ℂ) - A) * R = R * (t • (1 : Matrix E E ℂ) - A) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hr.eq]
  rw [hd, Matrix.mul_assoc, hz, ← mulVec_mulVec, ← mulVec_mulVec,
    sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self, mulVec_zero, mulVec_zero]

end QuantumSwitch.Young
