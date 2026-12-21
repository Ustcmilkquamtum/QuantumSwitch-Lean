import Accuracy.Optimal.Moments.InBasis

/-! # Measurement outcomes after a prefix, with no bound on the outcome set -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

set_option maxHeartbeats 650000

variable {k q : ℕ} [NeZero k] {c e : Bit} {A r B : ℝ} {P : Chain k q}
  {Ω : Type} {Y : Ω → Register}

namespace Chain

theorem finite_reading {D : P.Split} (h : DataBounds D A r) (hne : c ≠ e)
    (hb : ∀ K : P.Choice, K.wordCost c e ≤ B)
    (K : (z : Ω) → Matrix (Y z) P.Last ℂ) (v : Ω → Fin k → ℂ)
    (hv : ∀ z, weight (v z) = 1) {U : CMatrix (Fin k)} (hu : Uᴴ * U = 1) :
    Outcome.FiniteTest (fun z => (K z)ᴴ * K z) (fun z => P.reading c e (K z) (v z) U) B := by
  classical
  intro J inst z w hw hs
  let J' := Register.of J
  let T : P.Choice := {
    outcomes := J'
    dest := fun i => Y (z i)
    K := fun i => Outcome.scaled (K (z i)) (w i)
    total := (Outcome.scaled_total (Y := fun i => Y (z i)) (fun i => K (z i)) hw).le.trans hs
    dir := v ∘ z
    unit := fun i => hv (z i) }
  obtain ⟨L,a,ξ,ht,_⟩ := h.front_all (Fin.last q)
  have ht' : Tracks (X := P.Last) (n := q) a P.run ξ := ht
  apply le_trans _ (hb T)
  rw [← T.readings ht' hne hu]
  exact Finset.sum_le_sum fun i _ => (P.reading_scaled c e (K (z i)) (v (z i)) hu (hw i)).ge

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem general_reading {D : P.Split} (h : DataBounds D A r) (hne : c ≠ e) (hp : 0 ≤ B)
    (hb : ∀ K : P.Choice, K.wordCost c e ≤ B)
    (K : (z : Ω) → Matrix (Y z) P.Last ℂ)
    (hi : Integrable (fun z => (K z)ᴴ * K z) μ)
    (ht : (∫ z, (K z)ᴴ * K z ∂μ) ≤ 1)
    (v : Ω → Fin k → ℂ) (hv : ∀ z, weight (v z) = 1)
    {U : CMatrix (Fin k)} (hu : Uᴴ * U = 1)
    (hm : AEStronglyMeasurable (fun z => P.reading c e (K z) (v z) U) μ) :
    Integrable (fun z => P.reading c e (K z) (v z) U) μ ∧
    (∫ z, P.reading c e (K z) (v z) U ∂μ) ≤ B :=
  Outcome.integrate_measurable K _ hp hi ht (fun z => P.reading_nonneg c e (K z) (v z) U) hm
    (finite_reading h hne hb K v hv hu)

end Chain

end QuantumSwitch.Accuracy.Optimal.Moments
