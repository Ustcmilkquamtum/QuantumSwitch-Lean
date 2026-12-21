import Accuracy.Optimal.Moments.Alphabet
import Accuracy.Optimal.Moments.Compression

/-! # Norm and cost estimates for a spectator and a joint state -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {k n : ℕ} {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] {ℓ t B : ℝ}

def mag {T : Type} [Fintype T] (v : T → ℂ) := Real.sqrt (weight v)

variable (v : X → ℂ)

omit [DecidableEq X] in
theorem mag_nn : 0 ≤ mag v := Real.sqrt_nonneg _

omit [DecidableEq X] in
@[simp] theorem mag_sq : mag v ^ 2 = weight v := Real.sq_sqrt (weight_nonneg _)

omit [DecidableEq X] in
theorem mag_add (w : X → ℂ) : mag (v+w) ≤ mag v + mag w := weight_triangle _ _

omit [DecidableEq X] in
theorem mag_scale (z : ℂ) : mag (z • v) = ‖z‖ * mag v := by
  rw [mag,weight_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem mag_bound {A : Matrix Y X ℂ} {a : ℝ} (ha : 0 ≤ a) (h : Bound (a^2) A) :
    mag (A *ᵥ v) ≤ a * mag v := by
  apply le_of_sq_le_sq _ (mul_nonneg ha (mag_nn _))
  rw [mul_pow,mag_sq,mag_sq]
  exact h v

omit [DecidableEq X] in
theorem mag_overlap (w : X → ℂ) : ‖overlap v w‖ ≤ mag v * mag w := overlap_bound _ _

omit [DecidableEq X] in
theorem mag_energy (A : CMatrix X) : energy A v ≤ mag v * mag (A *ᵥ v) :=
  (Complex.re_le_norm _).trans (mag_overlap _ _)

omit [DecidableEq X] [DecidableEq Y] in
theorem mag_adjoint (A : Matrix Y X ℂ) :
    mag (A *ᵥ v)^2 ≤ mag v * mag (Aᴴ *ᵥ A *ᵥ v) := by
  have h := mag_overlap v (Aᴴ *ᵥ A *ᵥ v)
  rw [adjoint_pair,Matrix.conjTranspose_conjTranspose,overlap_self,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _)] at h
  rw [mag_sq]
  exact h

omit [DecidableEq X] in
theorem mag_le {a : ℝ} (ha : 0 ≤ a) (h : weight v ≤ a^2) : mag v ≤ a :=
  Real.sqrt_le_iff.mpr ⟨ha,h⟩

omit [DecidableEq X] in
theorem mag_square_le {a : ℝ} (h : mag v ≤ a) : weight v ≤ a^2 :=
  (mag_sq _).symm.le.trans (pow_le_pow_left₀ (mag_nn _) h 2)

omit [DecidableEq X] in
@[simp] theorem mag_zero : mag (0 : X → ℂ) = 0 := by simp [mag,weight]

end QuantumSwitch.Accuracy.Optimal.Moments
