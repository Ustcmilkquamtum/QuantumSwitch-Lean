import Accuracy.Optimal.Outcome.Kraus
import Accuracy.Optimal.Outcome.Rotation
import Verification.Audit

/-! # From finite Kraus sums to measurable outcomes -/

open QIT Matrix MeasureTheory QuantumSwitch QuantumSwitch.Accuracy
open Lower Lower.Frame Optimal Optimal.Outcome
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768

example {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Ω → E) (hi : Integrable f μ)
    {S : Set E} (hc : IsClosed S)
    (hs : ∀ (J : Type) [Fintype J] (z : J → Ω) (w : J → ℝ),
       (∀ i, 0 ≤ w i) → ∑ i, w i • f (z i) ∈ S) :
    (∫ z, f z ∂μ) ∈ S :=
  integral_of_sums f hi hc hs

example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Register}
    {Y : Ω → Register} {B : ℝ}
    (K : (z : Ω) → Matrix (Y z) X ℂ) (p : Ω → ℝ)
    (hb : 0 ≤ B) (hi : Integrable (fun z => (K z)ᴴ * K z) μ)
    (ht : (∫ z, (K z)ᴴ * K z ∂μ) ≤ 1)
    (hn : ∀ z, 0 ≤ p z) (hm : AEStronglyMeasurable p μ)
    (hp : ∀ (ι : Type) [Fintype ι] (z : ι → Ω) (w : ι → ℝ), (∀ i, 0 ≤ w i) →
      (∑ i, w i • ((K (z i))ᴴ * K (z i))) ≤ 1 → ∑ i, w i * p (z i) ≤ B) :
    Integrable p μ ∧ (∫ z, p z ∂μ) ≤ B :=
  integrate_measurable K p hb hi ht hn hm hp

run_cmd do
  for n in [``Outcome.FiniteTest.integrable, ``Outcome.FiniteTest.average,
    ``Outcome.integral_of_sums, ``Outcome.scaled_square, ``Outcome.scaled_total,
    ``Outcome.scaled_weight, ``Outcome.integrate_measurable, ``Outcome.rotation,
    ``Outcome.FiniteTest.raw, ``Outcome.FiniteTest.bound, ``Outcome.FiniteTest.single] do
    Verification.checkTheorem n
