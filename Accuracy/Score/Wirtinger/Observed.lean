import Accuracy.Score.Wirtinger.Theorem
import Accuracy.Score.Wirtinger.PhysicalLaw

/-!
# Evaluating the score on the observed probability space

The normalized two-stage functional equals the integral of the physical
derivative of the entire finite sum of private histories.
-/

open Matrix QIT MeasureTheory QuantumSwitch.Gaussian QuantumSwitch.Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I]
  {A : Type} {m q : A → ℕ} (H : ∀ j, Branch I (m j) (q j)) (s : Finset A)

theorem J_sum {f : A → CMatrix I → CMatrix I} {K : CMatrix I}
    (h : ∀ j ∈ s, DifferentiableAt ℝ (f j) K) :
    J (fun X => ∑ j ∈ s, f j X) K = ∑ j ∈ s, J (f j) K := by
  have hd (V : CMatrix I) :
      D (fun X => ∑ j ∈ s, f j X) K V = ∑ j ∈ s, D (f j) K V := by
    simp only [D_apply, fderiv_fun_sum h, _root_.sum_apply, Finset.smul_sum]
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  simp only [J_entry, hd, Matrix.sum_apply, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

def observed (K : CMatrix I) : CMatrix I := ∑ j ∈ s, raw (H j) K

theorem observed_smooth : ContDiff ℝ 1 (observed H s) :=
  ContDiff.sum fun j _ => raw_smooth (H j)

theorem observed_eq {K L : CMatrix I} (hL : Lᴴ * L = 1 - gram K) :
    observed H s K = physical H s K L :=
  Finset.sum_congr rfl fun j _ => raw_marginal (H j) K L hL

variable [Nonempty I] (u : Cutoff I) {p w δ α b : ℝ} {ℓ : ℕ}

theorem functional_observed (hp : 0 < p) (hq : p ≤ 1/4) :
    functional u H s p = ∫ K, J (observed H s) K ∂μ u p := by
  have hj (K : CMatrix I) : J (observed H s) K = ∑ j ∈ s, J (raw (H j)) K :=
    J_sum s (f := fun j => raw (H j))
      fun j _ => (raw_smooth (H j)).differentiable one_ne_zero K
  have hi := fun j (_ : j ∈ s) => J_integrable u hp hq (raw_smooth (H j))
  have ht := fun j (_ : j ∈ s) => (branch_parts u (H j) hp hq).left
  simp only [hj, functional, integrand, Finset.mul_sum]
  rw [integral_finsetSum _ hi, integral_finsetSum _ ht, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (J_expectation u hp hq (raw_smooth (H j))).symm

theorem observed_target (hp : 0 < p) (hq : p ≤ 1/4)
    (he : ∀ K L, Test p K L → traceNorm (center (physical H s K L) - prediction w L) ≤ δ) :
    ‖(∫ K, J (observed H s) K ∂μ u p) - idealValue I w‖ ≤ 2048 / p * δ := by
  rw [← functional_observed H s u hp hq]
  exact target_error u H s hp hq he

theorem observed_low (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    (hH : ∀ j ∈ s, low α (Γ I (m j)) * H j = H j)
    (hℓ : ∀ j ∈ s, q j ≤ ℓ)
    (hb : ∀ K L, Test p K L → (physical H s K L).trace.re ≤ b) :
    -(2 * ℓ / (Fintype.card I : ℝ)^2 + α / p) * b ≤
      (∫ K, J (observed H s) K ∂μ u p).re := by
  rw [← functional_observed H s u hp hq]
  exact family_low u H s ha hp hq hH hℓ hb

end QuantumSwitch.Accuracy.Score.Wirtinger
