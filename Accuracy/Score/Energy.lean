import Accuracy.Score.Trace

/-! # Trace perturbations of purified branches, including heterogeneous record spaces -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {A B J : Type} [Fintype A] [Fintype B]

def mass (X : Matrix A B ℂ) : ℝ := (X * Xᴴ).trace.re

theorem mass_nonneg (X : Matrix A B ℂ) : 0 ≤ mass X :=
  (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose X).trace_nonneg).1

theorem mass_abs (X : Matrix A B ℂ) :
    mass X = ∑ p : A × B, ‖X p.1 p.2‖^2 := by
  rw [mass, Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re]

theorem mass_cross (X Y : Matrix A B ℂ) :
    ‖(X * Yᴴ).trace‖ ≤ Real.sqrt (mass X) * Real.sqrt (mass Y) := by
  rw [mass_abs, mass_abs]
  refine le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt _ (fun p : A × B => ‖X p.1 p.2‖)
    (fun p => ‖Y p.1 p.2‖))
  have he : (X * Yᴴ).trace = ∑ p : A × B, X p.1 p.2 * star (Y p.1 p.2) := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [he]
  simpa only [norm_mul, norm_star] using
    norm_sum_le (Finset.univ : Finset (A × B)) (fun p => X p.1 p.2 * star (Y p.1 p.2))

theorem mass_isometry {C : Type} [Fintype C] [DecidableEq A]
    {U : Matrix C A ℂ} (h : Uᴴ * U = 1) (X : Matrix A B ℂ) : mass (U * X) = mass X := by
  rw [mass, mass, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc, h, Matrix.one_mul]

theorem purified_cross [DecidableEq A] (X Y : Matrix A B ℂ) :
    traceNorm (X * Yᴴ) ≤ Real.sqrt (mass X) * Real.sqrt (mass Y) := by
  obtain ⟨U,hU⟩ := traceNorm_variational_exists_unitary_abs_trace (X * Yᴴ)
  have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [← hU, Matrix.trace_mul_cycle]
  exact (mass_cross _ _).trans (by rw [mass_isometry hu])

theorem purified_sub [DecidableEq A] (X Y : Matrix A B ℂ) :
    traceNorm (X * Xᴴ - Y * Yᴴ) ≤
      (Real.sqrt (mass X) + Real.sqrt (mass Y)) * Real.sqrt (mass (X - Y)) := by
  have he : X * Xᴴ - Y * Yᴴ = X * (X-Y)ᴴ + (X-Y) * Yᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
  rw [he, add_mul, mul_comm (Real.sqrt (mass Y))]
  exact (traceNorm_add_le ..).trans (add_le_add (purified_cross ..) (purified_cross ..))

theorem change_mass [DecidableEq A] (X Y : Matrix A B ℂ) :
    traceNorm (X * Xᴴ - (X-Y) * (X-Y)ᴴ) ≤
      2 * Real.sqrt (mass X) * Real.sqrt (mass Y) + mass Y := by
  have he : X * Xᴴ - (X-Y) * (X-Y)ᴴ = (X * Yᴴ + Y * Xᴴ) - Y * Yᴴ := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  rw [he]
  refine (distance_triangle _ _).trans (add_le_add ?_ ?_)
  · rw [mul_assoc, two_mul]
    refine (traceNorm_add_le ..).trans (add_le_add (purified_cross ..) ?_)
    rw [mul_comm]
    exact purified_cross ..
  · rw [traceNorm_posSemidef_eq_trace_re _ (posSemidef_self_mul_conjTranspose _)]
    exact le_rfl

theorem change_sum {A B : J → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (A i)] (s : Finset J) (X Y : ∀ i, Matrix (A i) (B i) ℂ) :
    ∑ i ∈ s, traceNorm (X i * (X i)ᴴ - (X i - Y i) * (X i - Y i)ᴴ) ≤
      2 * Real.sqrt (∑ i ∈ s, mass (X i)) * Real.sqrt (∑ i ∈ s, mass (Y i)) +
        ∑ i ∈ s, mass (Y i) := by
  refine (Finset.sum_le_sum (fun i _ => change_mass (X i) (Y i))).trans ?_
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.sum_sqrt_mul_sqrt_le _ (fun i => mass_nonneg (X i)) (fun i => mass_nonneg (Y i)))
    (by norm_num)) le_rfl

end QuantumSwitch.Accuracy.Score
