import Accuracy.Score.Polar.Lower
import Accuracy.Score.Polar.Singular
import Verification.Audit

/-!
# A.S2.1, the smooth density and its application to the query bound

The audit exposes both Jacobians, the pushforward on the positive
cone, the actual smooth density and the score on the physical matrix.
The two flat volumes need no joint choice of normalization. The
low-spectrum hypothesis is imposed on each polynomial value.
-/

open Matrix QIT MeasureTheory QuantumSwitch QuantumSwitch.Accuracy.Score
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal ContDiff
open scoped QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (ν : Measure (CMatrix I)) [Measure.IsAddHaarMeasure ν]
    (η : Measure (Polar.Herm I)) [Measure.IsAddHaarMeasure η]

example (A : CMatrix I) :
    (Polar.right A).det = ‖A.det‖ ^ (2 * Fintype.card I) ∧
      |(Polar.congruence A).det| = ‖A.det‖ ^ (2 * Fintype.card I) :=
  ⟨Polar.det_right A,Polar.det_congruence A⟩

example : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    (ν.map Polar.gram).restrict (Polar.cone I) = c • η.restrict (Polar.cone I) :=
  ⟨_,Polar.ratio_pos ν η,Polar.ratio_finite ν η,Polar.flat_pushforward ν η⟩

example {p : ℝ} (hp : 0 < p) (hq : p ≤ 1/4) :
    ∃ (w : Polar.Window I) (a q : ℝ), 0 < a ∧ 0 < q ∧
      let g := Polar.density w a
      let φ := Polar.flatDensity p q g
      let μ := ν.withDensity (fun K => ENNReal.ofReal (φ K))
      let T := Polar.score p g
      ContDiff ℝ ∞ g ∧ (∀ Y, 0 ≤ g Y) ∧ (∫ Y, g Y ∂η) = 1 ∧
      (∫ Y, ‖Polar.grad g Y‖ ∂η) ≤ 912 * (Fintype.card I : ℝ) ∧
      ContDiff ℝ ∞ φ ∧ (∀ K, 0 ≤ φ K) ∧ HasCompactSupport φ ∧
      IsProbabilityMeasure μ ∧ μ.map (Polar.H p) = η.withDensity (fun Y => ENNReal.ofReal (g Y)) ∧
      (∀ᵐ K ∂μ, K ∈ tsupport φ) ∧
      (∀ K ∈ tsupport φ, IsUnit K ∧ Wirtinger.Interior p K ∧ ∃ L, Test p K L) ∧
      StronglyMeasurable T ∧ (∀ K, (T K).trace = 0) ∧ Integrable T μ ∧
      (∫ K, ‖T K‖ ∂μ) ≤ 1824 / p ∧
      ∀ r : CMatrix I → CMatrix I, ContDiff ℝ 1 r →
        Gaussian.MeanIdentity μ (Wirtinger.J r) (fun K => (T K * r K).trace) :=
  Polar.score_parts ν η hp hq

example {m q ℓ : ℕ} {α p t : ℝ} {g : Polar.Herm I → ℝ} (F : Branch I m q)
    [IsProbabilityMeasure (Polar.law ν p t g)]
    (hp : 0 < p) (hq : p ≤ 1/4) (ht : 0 < t)
    (hg : ContDiff ℝ ∞ g) (hw : Polar.InWindow g) (hn : ∀ Y, 0 ≤ g Y)
    (ha : 0 ≤ α) (hℓ : q ≤ ℓ)
    (hF : ∀ K L : CMatrix I, Test p K L →
      low α (Young.Bell.Γ I m) * (F * monomial q K) = F * monomial q K) :
    -(2 * ℓ / (Fintype.card I : ℝ)^2 + α / p) *
      (∫ K, mass (recordVector F K (CFC.sqrt (1 - Wirtinger.gram K))) ∂Polar.law ν p t g) ≤
      (∫ K, Wirtinger.J (Wirtinger.raw F) K ∂Polar.law ν p t g).re :=
  Polar.scorelow ν hp hq ht hg hw hn ha hℓ hF

example (D : Family I) (A : D.J → Type) [∀ j, Fintype (A j)] {w c ε : ℝ} {n : ℕ}
    (hk : 2 ≤ Fintype.card I) (hw : 1/3 ≤ w) (hw' : w ≤ 1)
    (hε : 0 < ε) (he : ε ≤ threshold c) (hq : ∀ j, D.q j ≤ n)
    (h : ∀ p, 0 < p → p ≤ 1/8 → ∀ K L, Test p K L →
      ∃ V, D.Hypotheses A K L w c ε p n V) :
    rate c * (Fintype.card I : ℝ)^2 / Real.sqrt ε ≤ (n : ℝ) :=
  Polar.lower D A hk hw hw' hε he ⟨hq,h⟩

run_cmd do
  for n in [``Polar.det_right_complex,``Polar.det_left_complex,``Polar.det_right,
    ``Polar.det_left,``Polar.det_congruence,``Polar.coordinate_product,
    ``Polar.singular_product,``Polar.singular_jacobian,``Polar.right_scale,``Polar.left_scale,
    ``Polar.congruence_scale,``Polar.cone_open,``Polar.kernel_constant,
    ``Polar.kernel_congruence,``Polar.balance,``Polar.ratio_pos,``Polar.ratio_finite,
    ``Polar.flat_gram,``Polar.flat_pushforward,``Polar.orbit_congr,``Polar.flat_polar,
    ``Polar.smoothing_support,``Polar.window_exists,``Polar.split_energy,
    ``Polar.sample_tail,``Polar.density_separate,
    ``Polar.normal_density,``Polar.normal_tail,``Polar.test_law,``Polar.test_moments,
    ``Polar.sharp_tail,``Polar.note_tail,``Polar.normal_mass,``Polar.grad_hermitian,
    ``Polar.grad_eval,``Polar.hs_bound,``Polar.energy_deriv,``Polar.bell_deriv,
    ``Polar.density_formula,``Polar.density_grad,``Polar.density_grad_bound,``Polar.normalized,
    ``Polar.H_interval,``Polar.H_deriv,``Polar.scalarD_formula,``Polar.dual_formula,
    ``Polar.grad_zero,``Polar.score_weighted,``Polar.score_trace,``Polar.score_bound,
    ``Polar.flat_compact,``Polar.transfer,``Polar.law_map,``Polar.dual_zero,
    ``Polar.flat_parts,``Polar.physical_parts,``Polar.score_estimate,``Polar.score_parts,
    ``Polar.law_rotate,``Polar.law_spin,``Polar.orbit_identity,``Polar.physical_coordinate,
    ``Polar.observed_target,``Polar.mass_trace,``Polar.same_records,``Polar.orbit_trace,
    ``Polar.orbit_low,``Polar.coefficient_low,``Polar.scorelow,
    ``Polar.observed_low,``Polar.obstruction,
    ``Polar.impossible,``Polar.lower] do
    Verification.checkTheorem n
