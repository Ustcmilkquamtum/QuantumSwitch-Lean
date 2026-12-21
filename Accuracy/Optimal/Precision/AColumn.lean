import Accuracy.Optimal.Precision.TakeA
import Accuracy.Optimal.Precision.DirectMean

/-! # The released A row and the unscaled moment sum -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Shared Shared.ColumnSite
namespace Setting
variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

open Target
variable (p : Trial K) (I : Finset (Fin q)) (c e : Bit)
  (J : Readout k (S.Rest C a)) (w : World k K) (V : Basis k)

theorem aPoint (z : J.labels) (x : Fin k) (m : Pair k) :
    weight (Film.act (S.observe C a J z)
      (∑ y, conj (J.dir z y) • S.aRow C a p I c e (x,y) m) w) =
      ‖fee K S.B‖^2 * weight (J.apply z
        (Parity.sectionOp I (S.Rest C a) c e x (J.dir z) m.1 m.2 *ᵥ
          S.takeOut C a (((S.capture C a).wave S.G S.O p).field w))) := by
  rw [Film.act_at,takeOut_measure]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,aRow]
  erw [S.takeOut_sum C a c e I x m (J.dir z)]
  rw [Readout.apply,Matrix.mulVec_smul,weight_scale]
  rfl

theorem aPrice :
    (∑ x, ∑ m, S.priceAt C a J (fun y => S.aRow C a p I c e (x,y) m) w) =
      ‖fee K S.B‖^2 * J.subBlock I c e (S.fixedField C a p w (w (World.A K))) := by
  simp only [priceAt,S.aPoint C a p I c e J w]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Pair k))
    (t := Finset.univ (α := J.labels))]
  rw [Finset.sum_comm]
  simp only [Readout.subBlock,Finset.mul_sum,fixedField,Function.update_eq_self]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
