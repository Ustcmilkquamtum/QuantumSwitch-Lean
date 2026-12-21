import Accuracy.Optimal.Precision.SectionBill
import Accuracy.Optimal.Moments.PrefixEstimate
import Accuracy.Optimal.Moments.RecordEstimate

/-! # No loss in restricting the marked positions -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
variable {X Y : Register} {c e : Bit}
namespace Readout
open Parity
variable (J : Readout k X) (I : Finset (Fin q))

variable [NeZero k] {P : Chain k q} {D : P.Split} {A r : ℝ}

theorem sumBill_int (h : Chain.DataBounds D A r) (J : Readout k P.Last) (hne : c ≠ e) :
    Integrable (J.sumBill c e P.run) unitaryHaarMeasure := by
  obtain ⟨L,a,ξ,ht,_⟩ := h.front_all (Fin.last q)
  have ht' : Tracks (X := P.Last) (n := q) a P.run ξ := ht
  exact integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun i _ =>
    (J.asChoice (P := P)).after_cont z i ht' hne

theorem subWord_le (h : Chain.DataBounds D A r) (J : Readout k P.Last) (hne : c ≠ e) :
    2 * J.subWord I c e P.run ≤ J.word c e P.run + J.word c e (Parity.twist I P).run := by
  let E := Parity.split I P D
  have ht : Chain.DataBounds E A r :=
    ⟨h.large,h.full,h.nn,h.small,h.normalized,Parity.controlled I P h.controlled,
      fun s => Parity.good I s (h.localGood s)⟩
  have hh (V : Basis k) : 2 * J.subBill I c e P.run V ≤
      J.sumBill c e P.run V + J.sumBill c e (Parity.twist I P).run V := by
    rw [show (Parity.twist I P).run = _ from funext (Parity.run I P)]
    exact J.subBill_le I hne (regular_run D) V
  have hn (V : Basis k) : 0 ≤ 2 * J.subBill I c e P.run V :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => weight_nonneg _)
  have h₀ := sumBill_int h J hne
  have h₁ := sumBill_int ht J hne
  have he := integral_mono_of_nonneg (Filter.Eventually.of_forall hn) (h₀.add h₁)
    (Filter.Eventually.of_forall hh)
  rw [integral_const_mul] at he
  exact he.trans_eq (integral_add h₀ h₁)

end Readout

end QuantumSwitch.Accuracy.Optimal.Precision
