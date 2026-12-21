import Accuracy.Optimal.Precision.DirectedRows

/-! # Integration of a directed family and all its finite multiplicities -/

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

variable (J : Readout k (S.Rest C a))

def priceAt (f : Fin k → Film k K (S.Evidence C a)) (w : World k K) :=
  ∑ z, weight (Film.act (S.observe C a J z) (∑ y, conj (J.dir z y) • f y) w)

theorem price_int (f : Fin k → Film k K (S.Evidence C a)) :
    Integrable (S.priceAt C a J f) (World.law k K) :=
  integrable_finsetSum _ fun _ _ => Film.integrable_weight _

theorem price_eq (f : Fin k → Film k K (S.Evidence C a)) :
    S.directed C a J f = ∫ w, S.priceAt C a J f w ∂World.law k K :=
  (integral_finsetSum _ (fun _ _ => Film.integrable_weight _)).symm

theorem price_sum {T : Type} [Fintype T] (f : T → Fin k → Film k K (S.Evidence C a)) :
    ∑ i, S.directed C a J (f i) =
      ∫ w, ∑ i, S.priceAt C a J (f i) w ∂World.law k K := by
  simp only [price_eq]
  exact (integral_finsetSum _ (fun i _ => S.price_int C a J (f i))).symm

theorem price_nn (f : Fin k → Film k K (S.Evidence C a)) (w : World k K) :
    0 ≤ S.priceAt C a J f w :=
  Finset.sum_nonneg fun _ _ => weight_nonneg _

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
