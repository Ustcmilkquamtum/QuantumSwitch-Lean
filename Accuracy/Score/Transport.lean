import Accuracy.Score.Ensemble
import Accuracy.Score.Overlap

/-! # Transport of the high spectral test to physical erasure records -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] {K L : CMatrix I} {p : ℝ} {m : ℕ}

theorem Test.hermitian (h : Test p K L) : Lᴴ = L := h.positive.posSemidef.isHermitian

theorem Test.posDef (h : Test p K L) (hp : 0 < p) : L.PosDef := by
  have hu := (positive_definite hp h.lower).isUnit
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu
  exact h.positive.posSemidef.posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right hu))

def liftR (m : ℕ) (M : CMatrix I) : CMatrix (I × Words m I) :=
  Mᵀ ⊗ₖ (1 : CMatrix (Words m I))

def pulled (α : ℝ) (L : CMatrix I) (m : ℕ) :=
  liftR m L⁻¹ * high α (Γ I m) * liftR m L⁻¹

theorem liftR_adjoint {M : CMatrix I} (hm : 0 ≤ M) (m : ℕ) :
    (liftR m M)ᴴ = liftR m M := (kron_nonneg hm.posSemidef.transpose.nonneg
      (zero_le_one' (CMatrix (Words m I)))).posSemidef.isHermitian

theorem liftR_mul (M N : CMatrix I) (m : ℕ) :
    liftR m M * liftR m N = liftR m (N * M) := by
  rw [liftR, liftR, liftR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.transpose_mul]

theorem liftR_mono {M N : CMatrix I} (h : M ≤ N) (m : ℕ) :
    liftR m M ≤ liftR m N :=
  kron_mono_left (transpose_mono h) zero_le_one

omit [Fintype I] in
theorem liftR_one (m : ℕ) (a : ℝ) :
    liftR m (a • (1 : CMatrix I)) = a • (1 : CMatrix (I × Words m I)) := by
  rw [liftR, transpose_smul, transpose_one, Matrix.smul_kronecker, one_kronecker_one]

theorem liftR_metric (h : Test p K L) (hp : 0 < p) (m : ℕ) :
    liftR m L * metric L⁻¹ L m = (1 : CMatrix I) ⊗ₖ power m L := by
  rw [liftR, metric, ← Matrix.mul_kronecker_mul, ← transpose_mul, inv_mul (h.posDef hp),
    transpose_one, Matrix.one_mul]

theorem inverse_metric (h : Test p K L) (hp : 0 < p) :
    L⁻¹ * L⁻¹ ≤ p⁻¹ • (1 : CMatrix I) := by
  have hb := inv_bound hp h.lower
  rwa [h.hermitian, Matrix.mul_inv_rev] at hb

theorem pulled_nonneg (h : Test p K L) (hp : 0 < p) (α : ℝ) (m : ℕ) :
    0 ≤ pulled α L m := by
  have he := ((high_nonneg α (Γ I m)).posSemidef.mul_mul_conjTranspose_same
    (liftR m L⁻¹)).nonneg
  rwa [liftR_adjoint (h.posDef hp).inv.posSemidef.nonneg] at he

theorem pulled_bound (h : Test p K L) (hp : 0 < p) (α : ℝ) (m : ℕ) :
    pulled α L m ≤ p⁻¹ • (1 : CMatrix (I × Words m I)) := by
  have he := sand_mono (high_le α (Γ I m)) (liftR m L⁻¹)
  rw [liftR_adjoint (h.posDef hp).inv.posSemidef.nonneg, Matrix.mul_one, liftR_mul] at he
  exact he.trans ((liftR_mono (inverse_metric h hp) m).trans (liftR_one m _).le)

theorem pulled_norm (h : Test p K L) (hp : 0 < p) (α : ℝ) (m : ℕ) :
    ‖pulled α L m‖ ≤ p⁻¹ := by
  let _ : CStarAlgebra (CMatrix (I × Words m I)) := {}
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) (pulled_nonneg h hp α m),
    Algebra.algebraMap_eq_smul_one]
  exact pulled_bound h hp α m

variable [Nonempty I]

theorem transport (h : Test p K L) (hp : 0 < p) (α : ℝ) (m : ℕ) :
    let P := high α (Γ I m)
    let V := (1 : CMatrix I) ⊗ₖ power m L
    V * P = liftR m L * P * liftR m L⁻¹ * V := by
  dsimp only
  have he : liftR m L⁻¹ * ((1 : CMatrix I) ⊗ₖ power m L) = metric L⁻¹ L m := by
    rw [liftR, metric, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hc := high_commute α (metric_reduces (h.posDef hp).inv.posSemidef.nonneg
    h.positive (inv_mul (h.posDef hp)) m)
  rw [Matrix.mul_assoc _ (liftR _ _), he, Matrix.mul_assoc, hc.eq,
    ← Matrix.mul_assoc, liftR_metric h hp]

theorem pulled_mixed (h : Test p K L) (hp : 0 < p) {α β : ℝ} (ha : 0 < α)
    (hm : (m : ℝ) ≤ β * (Fintype.card I : ℝ)^2) {X : CMatrix (Words m I)}
    (hx : 0 ≤ X) :
    (pulled α L m * (mixed I ⊗ₖ X)).trace.re ≤
      p⁻¹ * (β / α * X.trace.re) := by
  let R := liftR m L⁻¹
  let P := high α (Γ I m)
  let M := mixed I ⊗ₖ X
  have hr : R * M * R ≤ p⁻¹ • M := by
    have hb := kron_mono_left (transpose_mono (inverse_metric h hp)) hx
    rw [transpose_smul, transpose_one, Matrix.smul_kronecker, transpose_mul] at hb
    unfold M mixed R liftR
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, smul_comm]
    exact smul_le_smul_of_nonneg_left hb (by positivity)
  have ht : (pulled α L m * M).trace = (R * M * R * P).trace := by
    change (R * P * R * M).trace = _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  change (pulled α L m * M).trace.re ≤ _
  rw [ht]
  refine (pair_mono hr (high_nonneg α _)).trans ?_
  rw [Matrix.smul_mul, real_trace_smul, Matrix.trace_mul_comm]
  exact mul_le_mul_of_nonneg_left (high_mixed ha hm hx) (by positivity)

end QuantumSwitch.Accuracy.Score
