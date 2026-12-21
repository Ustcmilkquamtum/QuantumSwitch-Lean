import Accuracy.Optimal.Moments.PrefixEstimate
import Accuracy.Optimal.Outcome.Rotation
import Accuracy.Optimal.Outcome.Kraus

/-! # Frame-averaged response to a single measurement outcome -/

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

def reading (P : Chain k q) (c e : Bit) {D : Register} (K : Matrix D P.Last ℂ)
    (v : Fin k → ℂ) (U : CMatrix (Fin k)) : ℝ :=
  ∫ V, ∑ x, weight (∑ i, U x i •
    (((1 : CMatrix (Tape k q)) ⊗ₖ K) *ᵥ P.word c e i v V)) ∂unitaryHaarMeasure

theorem reading_nonneg (P : Chain k q) (c e : Bit) {D : Register} (K : Matrix D P.Last ℂ)
    (v : Fin k → ℂ) (U : CMatrix (Fin k)) : 0 ≤ P.reading c e K v U :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => weight_nonneg _

theorem reading_eq (P : Chain k q) (c e : Bit) {D : Register} (K : Matrix D P.Last ℂ)
    (v : Fin k → ℂ) {U : CMatrix (Fin k)} (hu : Uᴴ * U = 1) :
    P.reading c e K v U =
      ∫ V, ∑ i, weight (((1 : CMatrix (Tape k q)) ⊗ₖ K) *ᵥ P.word c e i v V)
        ∂unitaryHaarMeasure := by
  unfold reading
  exact integral_congr_ae (Filter.Eventually.of_forall fun V =>
    Outcome.rotation hu (fun i => ((1 : CMatrix (Tape k q)) ⊗ₖ K) *ᵥ P.word c e i v V))

theorem reading_scaled (P : Chain k q) (c e : Bit) {D : Register} (K : Matrix D P.Last ℂ)
    (v : Fin k → ℂ) {U : CMatrix (Fin k)} (hu : Uᴴ * U = 1)
    {w : ℝ} (hw : 0 ≤ w) :
    P.reading c e (Outcome.scaled K w) v U = w * P.reading c e K v U := by
  rw [P.reading_eq _ _ _ _ hu,P.reading_eq _ _ _ _ hu]
  simp_rw [Outcome.scaled_weight (D := Register.of (Tape k q)) K _ hw,← Finset.mul_sum]
  rw [integral_const_mul]

theorem Choice.readings (K : P.Choice) {L : Layers} {a : L.Rows (Data k)}
    {ξ : Packed L k q P.Last} (ht : Tracks a P.run ξ) (hne : c ≠ e)
    {U : CMatrix (Fin k)} (hu : Uᴴ * U = 1) :
    ∑ z, P.reading c e (K.K z) (K.dir z) U = K.wordCost c e := by
  simp_rw [P.reading_eq _ _ _ _ hu]
  change _ = ∫ V, ∑ z, ∑ i, weight (K.after z i c e V) ∂unitaryHaarMeasure
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun i _ => K.after_cont z i ht hne]
  rfl

end Chain

end QuantumSwitch.Accuracy.Optimal.Moments
