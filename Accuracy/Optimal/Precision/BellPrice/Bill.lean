import Accuracy.Optimal.Precision.BellPrice.Collect
import Accuracy.Optimal.Precision.BellPrice.PriceGram

/-! # The signed Bell inequality for a single row of any input film -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Shared.ColumnSite

variable [NeZero k] [NeZero K]

namespace Setting

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

open Double
variable (I : Finset (Fin q)) (b d : Bit) (x : Fin k)

def inputRow (u : Film k K (S.Evidence C a)) (y : Fin k) :=
  ∑ s ∈ I, Film.act (S.rowA C a b d s (x,y)) u

theorem inputRow_collect (v : Fin k → ℂ) (u : Film k K (S.Evidence C a)) :
    ∑ y, conj (v y) • S.inputRow C a I b d x u y =
      fee K S.B • Film.act (S.pairOp C a 1 (cutMark I b d x v)) u := by
  have h := congrArg (fun M => Film.act M u) (S.collect_row C a I b d x v)
  simpa only [Film.act_sum,Film.act_scale,totalRow,inputRow] using h

theorem inputRow_price (J : Readout k (S.Outside C a)) {P : CMatrix (Tape k q)}
    (hp : 0 ≤ P) (hm : ∀ v, weight v = 1 →
      (cutMark I b d x v)ᴴ * cutMark I b d x v ≤ P ⊗ₖ (1 : CMatrix (Fin k)))
    (u : Film k K (S.Evidence C a)) :
    S.directed C a (J.spread (S.refSplit C a)) (S.inputRow C a I b d x u) ≤
      ‖fee K S.B‖^2 * (u.duet (Film.act (liftPrice S C a P) u)).re := by
  let M (z : J.labels) := cutMark I b d x (J.dir z)
  have h := S.pay_cost C a J M hp (fun z => hm _ (J.unit z)) u
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [directed,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [inputRow_collect,map_smul,Film.mass_scale,Film.compose]
  rfl

theorem inputRow_bill (T : Finset (Fin q)) {P : CMatrix (Tape k q)}
    (hp : 0 ≤ P) (hm : ∀ v, weight v = 1 →
      (cutMark I b d x v)ᴴ * cutMark I b d x v ≤ P ⊗ₖ (1 : CMatrix (Fin k)))
    (u : Film k K (S.Evidence C a)) :
    (∑ t ∈ T, ∑ y, ∑ z, ((S.inputRow C a I b d x u y).duet
      (Film.act (S.Bline C a 0 t y z) (S.inputRow C a I b d x u z))).re) ≤
      ((k:ℝ)^2+T.card) * (‖fee K S.B‖^2 * (u.duet (Film.act (liftPrice S C a P) u)).re) := by
  obtain ⟨J,hJ⟩ := S.outside_measure C a 0 T
  exact (S.bill_mass C a _ 0 T hJ _).trans
    (mul_le_mul_of_nonneg_left (S.inputRow_price C a I b d x J hp hm u) (by positivity))


end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
