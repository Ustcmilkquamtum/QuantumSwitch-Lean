import Accuracy.Optimal.Directional.Exponential

/-!
# The signed Gaussian measurement and its Laplace transform

An outcome x supplies Z = xᴴ x. The list of sites selected by the two
X directions is resolved internally. The measurement keeps the two
groups coherent and leaves all external systems untouched.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open MeasureTheory Gaussian

abbrev normal (k : ℕ) := standard (Data k × Data k)

def symbol (u : Axes k) (n : ℕ) (x : Sample k) :=
  ∑ s : Finset (Fin n), (u.cut s)ᴴ *
    (collectiveEffect s.card x ⊗ₖ (1 : CMatrix (Axes.Other k s))) * u.cut s

theorem symbol_law (u : Axes k) (n : ℕ) : Law (u.rep n) (symbol u n) := by
  have ht : ∑ s : Finset (Fin n), (u.cut s)ᴴ * u.cut s = 1 := by
    simpa [show u.select + (1-u.select) = 1 by abel,power_one] using u.cut_total n 1
  exact Law.restrict (Y := fun s : Finset (Fin n) => Axes.Part k s)
    (fun s => (homogeneous_law (Data k) s.card).right (Axes.Other k s)) _ ht u.cut_rep

variable {X : Register}

def density (f : Tape k n × X → ℂ) (u : Axes k) (x : Sample k) :=
  energy (symbol u n x ⊗ₖ (1 : CMatrix X)) f

theorem density_nonneg (f : Tape k n × X → ℂ) (u : Axes k) (x : Sample k) :
    0 ≤ density f u x :=
  (Complex.nonneg_iff.mp ((((symbol_law u n).pos x).kronecker
    Matrix.PosSemidef.one).dotProduct_mulVec_nonneg f)).1

theorem density_mass (f : Tape k n × X → ℂ) (u : Axes k) :
    Integrable (density f u) (normal k) ∧
      (∫ x, density f u x ∂normal k) = weight f := by
  have h := ((symbol_law u n).total.right (Y := X)).energy f
  rw [Matrix.one_kronecker_one,energy_one] at h
  exact h

def transform (f : Tape k n × X → ℂ) (u : Axes k) (H : CMatrix (Data k))
    (x : Sample k) := Real.exp ((H * collectiveK x).trace.re) * density f u x

theorem transform_exact (f : Tape k n × X → ℂ) (u v : Axes k)
    {g d : Bit} (h : g ≠ d) {t : ℝ} (ht : t^2 < 1) :
    let D := Signed.probe v g d t
    let H := tiltLink g d (v.dir g) (v.dir d) t
    Integrable (transform f u H) (normal k) ∧
      (∫ x, transform f u H x ∂normal k) =
        (‖D.det‖⁻¹)^Fintype.card (Data k) *
        energy ((u.rep n).act D⁻¹ ⊗ₖ (1 : CMatrix X)) f := by
  intro D H
  have he : 1-D = H := by
    unfold D H
    rw [Signed.probe_eq,sub_sub_cancel]
  have hl := (((symbol_law u n).laplace D (Signed.probe_positive v h ht)).right
    (Y := X)).energy f
  simp only [tiltScore,he,Matrix.smul_kronecker,energy_scalar] at hl
  exact hl

theorem determinant_bound (v : Axes k) {g d : Bit} (h : g ≠ d) {t : ℝ}
    (ht : |t| ≤ 1/2) :
    (‖(Signed.probe v g d t).det‖⁻¹)^Fintype.card (Data k) ≤
      Real.exp (4 * k * t^2) := by
  have hu : t^2 ≤ 1/4 := by nlinarith [sq_abs t,abs_nonneg t]
  have he : ‖(Signed.probe v g d t).det‖⁻¹ ≤ Real.exp (2*t^2) := by
    rw [Signed.probe_det v h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),
      inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*t^2))
      (by linarith : 0 ≤ 1-t^2),mul_le_mul_of_nonneg_left hu (sq_nonneg t),sq_nonneg t]
  refine (pow_le_pow_left₀ (by positivity) he _).trans_eq ?_
  rw [← Real.exp_nat_mul]
  simp only [Data,Bit,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

end QuantumSwitch.Accuracy.Optimal.Directional
