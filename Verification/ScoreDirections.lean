import Accuracy.Score.Wirtinger.Theorem
import Accuracy.Score.Wirtinger.ProductRule
import Verification.Audit

/-!
# Accuracy note, Draft 2, Section S2.1, physical derivative

The score functional in the entries of K is compared with the real
Gaussian score, with exact sign and constants. The tests below include
the actual Haar average of the physical derivative and the resulting
trace-norm obstruction.
-/

open Matrix QIT MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open QuantumSwitch.Accuracy.Score QuantumSwitch.Accuracy.Score.Wirtinger
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

example {K : CMatrix I} (hk : IsUnit K) :
    J (fun X : CMatrix I => (Fintype.card I : ℂ)⁻¹ • (1 - Xᴴ * X)ᵀ) K =
      -(1 - 1 / (Fintype.card I : ℂ)^2) := ideal_J hk

example {m q : ℕ} (H : Branch I m q) (u : Cutoff I) {p : ℝ}
    (hp : 0 < p) (hq : p ≤ 1/4) :
    Gaussian.MeanIdentity (Gaussian.standard (I × I))
      (fun x => u.g x * ∫ U, J (raw H) (point p x U) ∂unitaryHaarMeasure)
      (fun x => u.g x * (S u p x * meanResponse H p x).trace) :=
  branch_parts u H hp hq

example {A : Type} {m q : A → ℕ} (H : ∀ j, Branch I (m j) (q j)) (s : Finset A)
    {p w δ α b : ℝ} {ℓ : ℕ}
    (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4)
    (hH : ∀ j ∈ s, low α (Young.Bell.Γ I (m j)) * H j = H j)
    (hℓ : ∀ j ∈ s, q j ≤ ℓ)
    (hb : ∀ K L, Test p K L → (physical H s K L).trace.re ≤ b)
    (he : ∀ K L, Test p K L → traceNorm (center (physical H s K L) - prediction w L) ≤ δ) :
    w * p / 2 * (1 - 1 / (Fintype.card I : ℝ)^2) ≤ scoreCost I α p ℓ * b + 1024 * δ :=
  Wirtinger.obstruction H s ha hp hq hH hℓ hb he

run_cmd do
  for n in [``coordinate_sum,``gram_lift,``coordinate_zero,``divergence_free,``response_jet,
    ``J_coordinate,``center_exchange,``divergence_relation,``score_relation,``ideal_J,
    ``gradient,``physical_F,``physical_score,``physical_low,``average_diff,``orbit_J,
    ``orbit_integrable,``raw_marginal,``raw_average,``raw_low,``S_zero,``S_trace,
    ``flat_zero,``S_weighted,``weighted_bound,``Z_ge,``S_integrable,``S_mean,``point_test,
    ``point_unit,``parts,``branch_parts,``family_parts,``family_score,``average_ideal,
    ``raw_D,``insert_metric,``product_rule,``target_dual,``target_error,``family_low,
    ``Wirtinger.obstruction] do
    Verification.checkTheorem n
