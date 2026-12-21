import Accuracy.Optimal.Directional.AllCuts
import Verification.Audit

/-!
# Coverage of Draft 3, Lemma S5.10

The checks below expose both quadratic forms, arbitrary measurable
outcomes with their choice of register, exact count probabilities and
the signed Laplace transform on every admissible real tilt. The final
signature applies the physical result at the cut between two calls.
-/

open QIT Matrix MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Precision Optimal.Directional Moments Shared
open scoped ComplexConjugate Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k n q K : ℕ} [NeZero k] [NeZero K] {X Y E : Register}
  {L C₁ C₂ C₅ θ b : ℝ} {f : Tape k n × X → ℂ}

example (h : Conclusions f L C₁ C₂ C₅ θ b) (g d : Bit) (hgd : g ≠ d)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → Register}
    (J : (z : Ω) → Matrix (Fin k × V z) X ℂ)
    (hj : Observable μ J) (hi : Integrable (fun z => (J z)ᴴ * J z) μ)
    (ht : (∫ z, (J z)ᴴ * J z ∂μ) ≤ 1)
    (x v : Ω → Fin k → ℂ) (mx : Coordinates μ x) (mv : Coordinates μ v)
    (hx : ∀ z, weight (x z) = 1) (hv : ∀ z, weight (v z) = 1) :
    let F := fun z => branch (J z) f
    let p := fun z => (overlap (F z)
      ((Directional.B n d (v z) ⊗ₖ (1 : CMatrix (V z))) *ᵥ F z)).re
    let s := fun z => weight
      ((Directional.C n g d (x z) (v z) ⊗ₖ (1 : CMatrix (V z))) *ᵥ F z)
    Integrable p μ ∧ (∫ z, p z ∂μ) ≤ C₁ * (1+L/k) ∧
      Integrable s μ ∧ (∫ z, s z ∂μ) ≤ C₁ * (1+L/k) :=
  h.measured g d hgd J hj hi ht x v mx mv hx hv

example (h : Conclusions f L C₁ C₂ C₅ θ b) (g d : Bit) (hgd : g ≠ d)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → Register}
    (J : (z : Ω) → Matrix (Fin k × V z) X ℂ)
    (hj : Observable μ J) (hi : Integrable (fun z => (J z)ᴴ * J z) μ)
    (ht : (∫ z, (J z)ᴴ * J z ∂μ) ≤ 1)
    (x : Fin k → Ω → Fin k → ℂ) (v : Ω → Fin k → ℂ)
    (mx : ∀ i, Coordinates μ (x i)) (mv : Coordinates μ v)
    (hx : ∀ i z, weight (x i z) = 1) (hv : ∀ z, weight (v z) = 1) :
    let s := fun z => ∑ i, weight
      ((Directional.C n g d (x i z) (v z) ⊗ₖ (1 : CMatrix (V z))) *ᵥ branch (J z) f)
    Integrable s μ ∧ (∫ z, s z ∂μ) ≤ C₁ * (k+L) :=
  h.summed g d hgd J hj hi ht x (fun _ => v) mx (fun _ => mv) hx (fun _ => hv)

example (h : Conclusions f L C₁ C₂ C₅ θ b) (d : Bit) (x y : Fin k → ℂ)
    (hx : weight x = 1) (hy : weight y = 1) :
    (∑ s : Finset (Fin n), Real.exp (θ * s.card) *
      weight ((Count.pattern (jointSite d x y) s ⊗ₖ (1 : CMatrix X)) *ᵥ f)) ≤
        Real.exp (C₂*L) :=
  h.joint d x y hx hy

example (h : Conclusions f L C₁ C₂ C₅ θ b) (u v : Axes k) (g d : Bit) (hgd : g ≠ d)
    (t : ℝ) (ht : |t| ≤ b) :
    let H := tiltLink g d (v.dir g) (v.dir d) t
    let p := fun x => Real.exp ((H * collectiveK x).trace.re) * Directional.density f u x
    Integrable p (Directional.normal k) ∧
      (∫ x, p x ∂Directional.normal k) ≤ Real.exp (C₅*(k+L)*t^2) :=
  h.laplace u v g d hgd t ht

example {c H : ℝ} (G : Geometry k) (O : Angles k K)
    (hc : 0 < c) (hc' : c ≤ 1/2) (hH : 1 ≤ H) (hO : CalibrationCode O c H)
    (hL : 1 ≤ load q k) (a : Tag K) (P : Deck (Device k K) X Y E q)
    (F : Frames k K) (r : P.live 0 → ℂ) (hr : weight r = 1) (U : Basis k) (s : Fin q) :
    let S := setup G O hc hc' hH hO hL
    Conclusions (X := middleSpace S a P s) (afterA S a P F r U s)
      (load q k) (Directional.constant K c H) (Double.rate K c H)
      (Double.rate K c H + 4) (theta H) (slope H) :=
  (middle_same _ a P F r U s).symm.conclusions
    (conclusions G O hc hc' hH hO hL a P F r hr U s.succ)

run_cmd do
  for n in [``Directional.calibration_all, ``Directional.identity_code,
    ``Directional.weaken, ``Directional.threshold,
    ``Directional.ceiling_capacity, ``Directional.slope_positive,
    ``Directional.charge_small, ``Directional.cost_bound,
    ``Directional.procedure_normalized, ``Directional.step_bound,
    ``Directional.paid, ``Directional.Paid.moment,
    ``Directional.Paid.source_moment, ``Directional.Shadow.collective_gram,
    ``Directional.Shadow.push_trace, ``Directional.Shadow.charge,
    ``Directional.sieve_probe, ``Directional.positive_as_square,
    ``Directional.C_mark, ``Directional.C_adjoint,
    ``Directional.B_nonneg, ``Directional.Moment.second,
    ``Directional.Moment.envelope, ``Directional.first_price,
    ``Directional.Paid.uniform, ``Directional.kernel_effect,
    ``Directional.bill_gram, ``Directional.bill_tape,
    ``Directional.weighted, ``Directional.average,
    ``Directional.Observable.bell, ``Directional.Observable.signed,
    ``Directional.Uniform.finite, ``Directional.Uniform.finite_basis,
    ``Directional.Uniform.bell, ``Directional.Uniform.signed,
    ``Directional.Uniform.basis, ``Directional.setup_uniform,
    ``Directional.directional_finite, ``Directional.directional,
    ``Directional.Count.projection, ``Directional.Count.distinct,
    ``Directional.Count.total, ``Directional.Count.generating,
    ``Directional.joint_projection, ``Directional.theta_positive,
    ``Directional.db2, ``Directional.signed_power,
    ``Directional.symbol_law, ``Directional.transform_exact,
    ``Directional.determinant_bound, ``Directional.emission_mass,
    ``Directional.signed_moment, ``Directional.SameTape.conclusions,
    ``Directional.afterB, ``Directional.middle_same,
    ``Directional.output_same, ``Directional.conclusions,
    ``Directional.complete, ``Directional.all_cuts] do
    Verification.checkTheorem n
