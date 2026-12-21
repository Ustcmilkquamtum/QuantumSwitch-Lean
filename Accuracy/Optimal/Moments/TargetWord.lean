import Accuracy.Optimal.Moments.ProjectionMean
import Accuracy.Optimal.Moments.ChargeAll

/-! # The measured word at one target and one memory outcome -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

namespace Chain

variable (P : Chain k q)

omit [NeZero k] in
theorem word_wave (hne : c ≠ e) (hv : weight v = 1) (i : Fin k) :
    P.word c e i v = wave (fixedTarget c i v hv) c e P.run := by
  funext V
  have he (b d : Fin k) :
      ((fixedTarget c i v hv).rep q).unit (c,b) (e,d) =
        collectiveOp q (mark c e i v b d) := by
    change collectiveOp q ((fixedTarget c i v hv).unitOp (c,b) (e,d)) = _
    rw [fixedTarget_unit _ _ _ _ _ hne]
  simp only [word,wave,Finset.sum_apply,he,recordAction,perform,totalMark]
  rfl

namespace Choice
variable {P} (K : P.Choice) (z : K.outcomes) (i : Fin k) {ξ : Packed L k q P.Last}

def after (c e : Bit) (V : Basis k) := K.measure z (P.word c e i (K.dir z) V)

theorem after_coeff (ht : Tracks a P.run ξ) (hne : c ≠ e) :
    Tracks a (X := K.dest z) (K.after z i c e)
      (liftOp (K.dest z) ((mix (fixedTarget c i (K.dir z) (K.unit z)) L q).paired c e) *ᵥ
        K.pick z ξ) := by
  let u := fixedTarget c i (K.dir z) (K.unit z)
  have hh := (ht.wave u c e).memory (Y := K.dest z) (K.K z)
  rw [Matrix.mulVec_mulVec,spect_move (X := P.Last) (Y := K.dest z),
    ← Matrix.mulVec_mulVec,← P.word_wave hne (K.unit z)] at hh
  exact hh

theorem after_cont (ht : Tracks a P.run ξ) (hne : c ≠ e) :
    Integrable (fun V => weight (K.after z i c e V)) unitaryHaarMeasure := by
  unfold weight
  apply integrable_finsetSum
  intro y _
  exact (((K.after_coeff z i ht hne).regular y).continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def valueAt (c e : Bit) (ξ : Packed L k q P.Last) :=
  readCost (fixedTarget c i (K.dir z) (K.unit z)) c e (X := K.dest z) (K.pick z ξ) 1

theorem after_le (ht : Tracks a P.run ξ) (hne : c ≠ e) :
    (∫ V, weight (K.after z i c e V) ∂unitaryHaarMeasure) ≤
      ∫ x, K.valueAt z i c e ξ x ∂standard (Data k × Data k) :=
  (K.after_coeff z i ht hne).size.le.trans (read_compress _ hne _)

end Choice
end Chain

end QuantumSwitch.Accuracy.Optimal.Moments
