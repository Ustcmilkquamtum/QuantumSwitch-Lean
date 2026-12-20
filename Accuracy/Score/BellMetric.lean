import Accuracy.Score.Order
import Accuracy.Score.BellSites
import Accuracy.Score.Threshold

/-!
# The negative term in the low-score inequality

The calculation uses the squared metric directly. On the low subspace,
the total Bell insertion is bounded by k α / p times the physical
metric, with no penalty proportional to the number of erasures.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I]

theorem bellInsert_adjoint (m : ℕ) {M : CMatrix I} (hm : 0 ≤ M) :
    (bellInsert M m)ᴴ = bellInsert M m := by
  simp only [bellInsert, conjTranspose_sum, conjTranspose_kronecker, site_adjoint,
    unit, Matrix.conjTranspose_single, star_one,
    show Mᴴ = M from hm.posSemidef.isHermitian]
  exact Finset.sum_comm

theorem metric_nonneg {D M : CMatrix I} (hd : 0 ≤ D) (hm : 0 ≤ M) (m : ℕ) :
    0 ≤ metric D M m :=
  kron_nonneg hd.posSemidef.transpose.nonneg (power_nonneg m hm)

omit [DecidableEq I] in
theorem metric_mul {D M D' M' : CMatrix I} (m : ℕ) :
    metric D M m * metric D' M' m = metric (D'*D) (M*M') m := by
  rw [metric, metric, metric, ← Matrix.mul_kronecker_mul, Matrix.transpose_mul, power_mul]

omit [Fintype I] in
theorem metric_one (m : ℕ) : metric (1 : CMatrix I) 1 m = 1 := by
  rw [metric, Matrix.transpose_one, power_one, Matrix.one_kronecker_one]

variable [Nonempty I]
theorem metric_reduces {D M : CMatrix I} (hd : 0 ≤ D) (hm : 0 ≤ M)
    (h : D*M = 1) (m : ℕ) : Commute (Γ I m) (metric D M m) := by
  have hh := bellInsert_adjoint m hm
  rw [bell_transfer D M h, conjTranspose_smul, star_natCast, conjTranspose_mul,
    show (Γ I m)ᴴ = Γ I m from (Γ_nonneg _).isHermitian,
    show (metric D M m)ᴴ = metric D M m from (metric_nonneg hd hm m).posSemidef.isHermitian] at hh
  exact (smul_right_injective (CMatrix (I × Words m I))
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card I : ℂ) ≠ 0) hh).symm

omit [Nonempty I] in
theorem metric_bound {M : CMatrix I} {p : ℝ} (hp : 0 < p)
    (h : p • (1 : CMatrix I) ≤ M) (m : ℕ) :
    metric M⁻¹ M m ≤ p⁻¹ • ((1 : CMatrix I) ⊗ₖ power m M) := by
  have he := transpose_mono (inv_bound hp h)
  rw [Matrix.transpose_smul, Matrix.transpose_one] at he
  rw [metric, ← Matrix.smul_kronecker]
  exact kron_mono_left he (power_nonneg m (positive_definite hp h).posSemidef.nonneg)

omit [Nonempty I] in
theorem low_product_bound {N Q : CMatrix I} {α : ℝ} (ha : 0 ≤ α)
    (hn : 0 ≤ N) (hq : 0 ≤ Q) (hc : Commute N Q) :
    low α N * (N * Q) * low α N ≤ α • Q := by
  have hp := low_commute α hc
  have hn' := low_commute α (Commute.refl N)
  have he := mul_mono_left (low_bound α hn) hq (hp.mul_left hc) (hp.smul_left α)
  rw [Matrix.smul_mul] at he
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ Q, ← hp.eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ N, ← hn'.eq, ← Matrix.mul_assoc, low_square]
  refine he.trans (smul_le_smul_of_nonneg_left ?_ ha)
  simpa using mul_mono_left (low_le α N) hq hp (Commute.one_left Q)

theorem low_bell_bound {M : CMatrix I} {p α : ℝ} (hp : 0 < p) (ha : 0 ≤ α)
    (h : p • (1 : CMatrix I) ≤ M) (m : ℕ) :
    let P := low α (Γ I m)
    P * bellInsert M m * P ≤
      ((Fintype.card I : ℝ) * (α / p)) • ((1 : CMatrix I) ⊗ₖ power m M) := by
  dsimp only
  have hm := positive_definite hp h
  have hm' := hm.posSemidef.nonneg
  have hd := hm.inv.posSemidef.nonneg
  have h₁ := low_product_bound ha (Γ_nonneg m).nonneg (metric_nonneg hd hm' m)
    (metric_reduces hd hm' (inv_mul hm) m)
  have h₂ := h₁.trans (smul_le_smul_of_nonneg_left (metric_bound hp h m) ha)
  rw [smul_smul, ← div_eq_mul_inv] at h₂
  rw [bell_transfer _ _ (inv_mul hm), Matrix.mul_smul, Matrix.smul_mul,
    ← Complex.ofReal_natCast, real_smul, mul_smul]
  exact smul_le_smul_of_nonneg_left h₂ (by positivity)

end QuantumSwitch.Accuracy.Score
