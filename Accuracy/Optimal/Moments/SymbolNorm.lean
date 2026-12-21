import Accuracy.Optimal.Shared.TapeSymbol
import Accuracy.Optimal.Moments.Amplitude
import Accuracy.Optimal.Moments.ReadCost

/-! # Elementary uniform bound on the record symbol before truncation -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

theorem norm_site (s : Fin n) (T : CMatrix I) : ‖atSite s T‖ ≤ ‖T‖ := by
  have h : Tᴴ * T ≤ ‖T‖^2 • (1 : CMatrix I) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
      (Matrix.posSemidef_conjTranspose_mul_self _).nonneg).mp
    rw [Matrix.l2_opNorm_conjTranspose_mul_self,sq]
  have hh := ColumnSite.site_mono s h
  rw [← site_mul,← ColumnSite.site_adjoint,ColumnSite.site_smul,ColumnSite.site_one,
    ← Algebra.algebraMap_eq_smul_one] at hh
  have ht := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg).mpr hh
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,← sq] at ht
  exact le_of_sq_le_sq ht (norm_nonneg _)

theorem norm_collective (n : ℕ) (T : CMatrix I) : ‖collectiveOp n T‖ ≤ n*‖T‖ := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => norm_site (n := n) i T

theorem Axes.norm_place (u : Axes k) (T : CMatrix (Data k)) : ‖u.place T‖ ≤ ‖T‖ := by
  have he : ‖u.embed‖ = 1 := by
    have hi := Matrix.l2_opNorm_conjTranspose_mul_self u.embed
    rw [u.isometry,norm_one] at hi
    nlinarith [norm_nonneg u.embed]
  unfold place
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose,he,mul_one]
  exact (Matrix.l2_opNorm_mul _ _).trans_eq (by rw [he,one_mul])

omit [NeZero k] in
theorem symbol_comm (q : ℕ) (hne : c ≠ e) (v : Fin k → ℂ) (Z : CMatrix (Fin k))
    (x y : Fin k) : Commute (symbol q c e v Z x) (symbol q c e v Z y) := by
  unfold Commute SemiconjBy
  rw [TapeLayout.symbol_band,TapeLayout.symbol_band,TapeLayout.band_mul,TapeLayout.band_mul]
  exact congrArg TapeLayout.band (funext fun s =>
    (ColumnSite.moveSum_commute s.card v (off_sq c e hne Z) x y).eq)

theorem symbol_bound (q : ℕ) (hne : c ≠ e) (hv : weight v = 1)
    (Z : CMatrix (Fin k)) (x : Fin k) : ‖symbol q c e v Z x‖ ≤ q * ‖Z‖ := by
  let u := fixedTarget c x v hv
  have he : symbol q c e v Z x = collectiveOp q (u.place (off c e Z)) := by
    rw [Axes.place_off]
    simp only [symbol,TapeLayout.collective_scale,TapeLayout.collective_sum,
      u,fixedTarget_unit c e x v hv hne]
  rw [he]
  exact (norm_collective q _).trans (mul_le_mul_of_nonneg_left
    ((u.norm_place _).trans (off_norm c e Z)) (Nat.cast_nonneg _))

end QuantumSwitch.Accuracy.Optimal.Moments
