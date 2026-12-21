import Accuracy.Optimal.Moments.TargetWord

/-! # A single memory-controlled measurement of all the targets -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

namespace Chain.Choice
variable {P : Chain k q} (K : P.Choice) (z : K.outcomes) (i : Fin k)
  {ξ : Packed L k q P.Last}

omit [NeZero k] in
theorem value_int :
    Integrable (K.valueAt z i c e ξ) (standard (Data k × Data k)) :=
  (readIntegral _ _ _ _ _).1

omit [NeZero k] in
theorem value_eq (hne : c ≠ e) (x : Sample k) :
    K.valueAt z i c e ξ x =
      weight (bundle q (K.dest z) (L.Space (Data k)) c e (K.dir z) (outcome c e false x) i *ᵥ
        K.pick z (observed ξ x)) := by
  have h₁ : observed (L := L) (X := K.dest z) (K.pick z ξ) x =
      K.pick z (observed ξ x) := by
    simp only [observed,pick,Matrix.mulVec_mulVec,spect_move (X := P.Last) (Y := K.dest z)]
  rw [valueAt,readCost,pow_one,shot,lamp_on_tape,← Axes.random_eq,h₁]
  simp [fixedTarget,Ne.symm hne,Column.random,Pi.single_apply,ite_smul,bundle,stow]

omit [NeZero k] in
theorem picked_eq (hne : c ≠ e) (x : Sample k) :
    pickedCost K c e ξ x = ∑ z, ∑ i, K.valueAt z i c e ξ x := by
  simp only [K.value_eq _ _ hne]
  rfl

theorem word_le (ht : Tracks a P.run ξ) (hne : c ≠ e) :
    K.wordCost c e ≤ ∫ x, pickedCost K c e ξ x ∂standard (Data k × Data k) := by
  change (∫ V, ∑ z, ∑ i, weight (K.after z i c e V) ∂unitaryHaarMeasure) ≤ _
  simp only [K.picked_eq hne]
  rw [integral_finsetSum _ (fun z _ => integrable_finsetSum _ fun i _ =>
      K.after_cont z i ht hne),
    integral_finsetSum _ (fun z _ => integrable_finsetSum _ fun i _ => K.value_int z i)]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [integral_finsetSum _ (fun i _ => K.after_cont z i ht hne),
    integral_finsetSum _ (fun i _ => K.value_int z i)]
  exact Finset.sum_le_sum fun i _ => K.after_le z i ht hne

end Chain.Choice

end QuantumSwitch.Accuracy.Optimal.Moments
