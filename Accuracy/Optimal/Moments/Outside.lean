import Accuracy.Optimal.Moments.Targets
import Accuracy.Optimal.Moments.CountMoment

/-!
# Moving the outside measurement through selected actions

The outcome is summed only after a common direction has been fixed.
No commutation is required on the last memory itself.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open Matrix QIT Lower Lower.Frame
open scoped Kronecker ComplexOrder MatrixOrder

variable {k q : ℕ} {P : Chain k q}

theorem energy_sum {I T : Type} [Fintype T] (s : Finset I) (F : I → CMatrix T)
    (u : T → ℂ) :
    energy (∑ i ∈ s, F i) u = ∑ i ∈ s, energy (F i) u := by
  simp only [energy, Matrix.sum_mulVec,overlap_sum_right,Complex.re_sum]

namespace Chain.Choice

variable (K : P.Choice)

theorem outside {Y : Type} [Fintype Y] [DecidableEq Y] (u : Y × P.Last → ℂ)
    (B : CMatrix Y) (hb : B.PosSemidef) :
    ∑ z, energy (B ⊗ₖ (1 : CMatrix (K.dest z)))
      (((1 : CMatrix Y) ⊗ₖ K.K z) *ᵥ u) ≤ energy (B ⊗ₖ (1 : CMatrix P.Last)) u := by
  simp only [energy_pull,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [← energy_sum]
  have h : ∑ z, B ⊗ₖ ((K.K z)ᴴ * K.K z) = B ⊗ₖ ∑ z, (K.K z)ᴴ * K.K z := by
    ext
    simp [Matrix.sum_apply,Finset.mul_sum]
  rw [h]
  exact energy_mono (kron_mono hb K.total) u

theorem measure_weight (v : P.State → ℂ) :
    ∑ z, weight (K.measure z v) ≤ weight v := by
  simpa only [Matrix.one_kronecker_one,energy_one,measure] using!
    K.outside v 1 Matrix.PosSemidef.one

theorem measure_tilt (u : Axes k) {T : ℝ} (hT : 0 < T) (v : P.State → ℂ) :
    ∑ z, u.countWeight T (K.measure z v) ≤ u.countWeight T v := by
  simp only [Axes.countWeight_eq]
  have hh : u.select.PosSemidef := by
    rw [u.select_eq]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  exact K.outside v _ (power_positive (Matrix.PosSemidef.one.add (hh.smul (by positivity))))

theorem measure_transfer (z : K.outcomes) (v : P.State → ℂ)
    (u : Axes k) (c e : Bit) (p : Fin k × Fin k) :
    u.transfer q (K.dest z) c e p *ᵥ K.measure z v =
      K.measure z (u.transfer q P.Last c e p *ᵥ v) := by
  simp only [measure,Axes.transfer,letters_def,Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

theorem measure_mass (u : Axes k) (c e : Bit) (m : ℕ) (v : P.State → ℂ) :
    ∑ z, Column.mass (u.transfer q (K.dest z) c e) m (K.measure z v) ≤
      Column.mass (u.transfer q P.Last c e) m v := by
  induction m generalizing v with
  | zero => exact K.measure_weight v
  | succ m ih =>
    simp only [Column.mass_succ,measure_transfer]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun _ _ => ih _

end Chain.Choice
end QuantumSwitch.Accuracy.Optimal.Moments
