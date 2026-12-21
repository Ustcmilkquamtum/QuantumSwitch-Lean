import Accuracy.Optimal.Directional.Result
import Accuracy.Optimal.Directional.Calibration
import Accuracy.Optimal.Directional.Joint
import Accuracy.Optimal.Directional.SignedMoment
import Accuracy.Optimal.Shared.Calibration.Selection

/-!
# Uniformly calibrated two-direction estimates

Eight orientations work with one set of constants for every positive
dimension and all L ≥ 1. The calibration functions can be chosen
measurably. All moment and measurement estimates apply to the same
prefix vector of the same physical experiment.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

open MeasureTheory

variable {X : Register}

/-- The two pointwise moment estimates and the two externally measured
bounds, all for the same vector. -/
structure Conclusions (f : Tape k n × X → ℂ) (L C₁ C₂ C₅ θ b : ℝ) : Prop where
  normalized : weight f = 1
  joint : ∀ d : Bit, ∀ x y : Fin k → ℂ, weight x = 1 → weight y = 1 →
    (∑ s : Finset (Fin n), Real.exp (θ * s.card) * Count.probability (jointSite d x y) f s)
      ≤ Real.exp (C₂*L)
  mass : ∀ u : Axes k, Integrable (density f u) (normal k) ∧
    (∫ x, density f u x ∂normal k) = 1
  laplace : ∀ u v : Axes k, ∀ g d : Bit, g ≠ d → ∀ t : ℝ, |t| ≤ b →
    let H := tiltLink g d (v.dir g) (v.dir d) t
    Integrable (transform f u H) (normal k) ∧
      (∫ x, transform f u H x ∂normal k) ≤ Real.exp (C₅*(k+L)*t^2)
  operator : ∀ g d : Bit, g ≠ d → Uniform f g d L C₁
  measured : ∀ g d : Bit, g ≠ d →
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → Register}
      (J : (z : Ω) → Matrix (Fin k × V z) X ℂ),
    Observable μ J → Integrable (fun z => (J z)ᴴ * J z) μ → (∫ z, (J z)ᴴ * J z ∂μ) ≤ 1 →
    ∀ x v : Ω → Fin k → ℂ, Coordinates μ x → Coordinates μ v →
    (∀ z, weight (x z) = 1) → (∀ z, weight (v z) = 1) →
      Integrable (fun z => bellRead f (J z) d (v z)) μ ∧
      (∫ z, bellRead f (J z) d (v z) ∂μ) ≤ C₁ * (1+L/k) ∧
      Integrable (fun z => signedRead f (J z) g d (x z) (v z)) μ ∧
      (∫ z, signedRead f (J z) g d (x z) (v z) ∂μ) ≤ C₁ * (1+L/k)
  summed : ∀ g d : Bit, g ≠ d →
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → Register}
      (J : (z : Ω) → Matrix (Fin k × V z) X ℂ),
    Observable μ J → Integrable (fun z => (J z)ᴴ * J z) μ → (∫ z, (J z)ᴴ * J z ∂μ) ≤ 1 →
    ∀ x v : Fin k → Ω → Fin k → ℂ,
      (∀ a, Coordinates μ (x a)) → (∀ a, Coordinates μ (v a)) →
      (∀ a z, weight (x a z) = 1) → (∀ a z, weight (v a z) = 1) →
      Integrable (fun z => ∑ a, signedRead f (J z) g d (x a z) (v a z)) μ ∧
      (∫ z, ∑ a, signedRead f (J z) g d (x a z) (v a z) ∂μ) ≤ C₁ * (k+L)

variable {Y E : Register} {c H : ℝ} [NeZero k] [NeZero K]

theorem conclusions (G : Geometry k) (O : Angles k K) (hc : 0 < c) (hc' : c ≤ 1/2)
    (hH : 1 ≤ H) (hO : CalibrationCode O c H) (hL : 1 ≤ load q k)
    (a : Tag K) (P : Deck (Device k K) X Y E q) (F : Frames k K)
    (r : P.live 0 → ℂ) (hr : weight r = 1) (U : Basis k) (i : Fin (q+1)) :
    Conclusions (prefixVector (setup G O hc hc' hH hO hL) a P F r U i) (load q k)
      (constant K c H) (Double.rate K c H) (Double.rate K c H + 4) (theta H) (slope H) := by
  let S := setup G O hc hc' hH hO hL
  have cap := ceiling_capacity K hc hL
  refine ⟨((procedure_split S a P F r).weight_eq U i).trans (procedure_normalized S a P F r hr),
    db2 S a P F r hr U i hL le_rfl cap,emission_mass S a P F r hr U i,
    fun u v _ _ hgd _ ht => signed_moment S a P F r hr U i hL le_rfl cap u v hgd ht,
    fun _ _ hgd => setup_uniform G O hc hc' hH hO hL a P F r hr U i hgd,?_,?_⟩
  · intro g d hgd Ω _ μ V J hj hi ht
    exact (directional G O hc hc' hH hO hL a P F r hr U i hgd J hj hi ht).1
  · intro g d hgd Ω _ μ V J hj hi ht
    exact (directional G O hc hc' hH hO hL a P F r hr U i hgd J hj hi ht).2

/-- No choice of constants or existence of a code is assumed. -/
theorem complete :
    ∃ (c H : ℝ) (hc : 0 < c) (hc' : c ≤ 1/2) (hH : 1 ≤ H)
      (C₁ C₂ C₅ θ b : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₅ ∧ 0 < θ ∧ 0 < b ∧ b ≤ 1/2 ∧
    ∀ (k : ℕ) [NeZero k], ∃ (O : Angles k 8) (hO : CalibrationCode O c H),
      (∃ f : Calibration.Cuts k 8 → Calibration.Witness k 8, Measurable f ∧
        ∀ P, Calibration.Admissible c P → Calibrated O P.1 P.2 (f P).1 (f P).2 H) ∧
      ∀ {q : ℕ} (hL : 1 ≤ load q k) (G : Geometry k) (a : Tag 8)
        {X Y E : Register} (P : Deck (Device k 8) X Y E q)
        (F : Frames k 8) (r : P.live 0 → ℂ), weight r = 1 →
      ∀ U : Basis k, ∀ i : Fin (q+1),
        Conclusions (prefixVector (setup G O hc hc' hH hO hL) a P F r U i)
          (load q k) C₁ C₂ C₅ θ b := by
  obtain ⟨c,H,hc,hc',hH,h⟩ := calibration_all
  have hr := zero_lt_one.trans_le (Double.large_rate 8 c H)
  refine ⟨c,H,hc,hc',hH,constant 8 c H,Double.rate 8 c H,Double.rate 8 c H + 4,
    theta H,slope H,constant_positive _ _ _,hr,by positivity,theta_positive hH,
    slope_positive hH,slope_le hH,?_⟩
  intro k _
  obtain ⟨O,hO⟩ := h k
  refine ⟨O,hO,Calibration.select_code hO (zero_le_one.trans hH),?_⟩
  intro q hL G a X Y E P F r hv U i
  exact conclusions G O hc hc' hH hO hL a P F r hv U i

end QuantumSwitch.Accuracy.Optimal.Directional
