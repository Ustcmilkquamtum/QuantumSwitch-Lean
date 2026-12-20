import QuantumSwitch.Gaussian.NetMean
import QuantumSwitch.Gaussian.Wishart

/-! # A real, nonnegative bound for the ordinary Wick permutation sum -/

open Equiv MeasureTheory Finset
noncomputable section
namespace QuantumSwitch.Gaussian

def loops (k : ℕ) {p : ℕ} (σ : Perm (Fin p)) : ℝ :=
  (k:ℝ)^cycles σ * (k:ℝ)^cycles (finRotate p * σ)

theorem loops_nonneg (k : ℕ) {p : ℕ} (σ : Perm (Fin p)) : 0 ≤ loops k σ := by
  unfold loops
  positivity

theorem loops_cast (k : ℕ) {p : ℕ} (σ : Perm (Fin p)) :
    (loops k σ : ℂ) = loopWeight k σ := by simp [loops,loopWeight]

theorem loop_moment (I : Type) [Fintype I] [DecidableEq I] {p : ℕ} (hp : 0 < p) :
    (∫ x, (wishart p x).re ∂standard (I × I)) =
      ∑ σ : Perm (Fin p), loops (Fintype.card I) σ := by
  have h : (∫ x, (wishart p x).re ∂standard (I × I)) =
      (∫ x, wishart p x ∂standard (I × I)).re := integral_re (wishart_integrable I hp)
  rw [h,wishart_mean I hp,Complex.re_sum]
  simp only [← loops_cast,Complex.ofReal_re]

theorem loop_bound (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (∑ σ : Perm (Fin (2*Fintype.card I)), loops (Fintype.card I) σ) ≤
      Fintype.card I * (648 * (Fintype.card I:ℝ))^(2*Fintype.card I) := by
  have hp : 0 < 2*Fintype.card I := by positivity
  rw [← loop_moment I hp]
  exact square_trace I (wishart_integrable I hp).re

end QuantumSwitch.Gaussian
