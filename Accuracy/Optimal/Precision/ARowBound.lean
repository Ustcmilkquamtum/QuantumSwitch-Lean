import Accuracy.Optimal.Precision.AColumn
import Accuracy.Optimal.Precision.SteerComb

/-! # Integrating the A row against the full frame distribution -/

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
variable (p : Trial K) (I : Finset (Fin q))
  (J : Readout k (S.Rest C a)) (w : World k K) (V : Basis k)

variable {D : ℝ} {c e : Bit}

theorem a_bound (h : S.Sees C a D) (hne : c ≠ e) :
    (∑ x, ∑ m, S.directed C a J (fun y => S.aRow C a p I c e (x,y) m)) ≤
      ‖fee K S.B‖^2*D*(k:ℝ)^3*load q k := by
  let f := fun x m y => S.aRow C a p I c e (x,y) m
  have he : (∑ x, ∑ m, S.directed C a J (f x m)) =
      ∫ w, ∑ x, ∑ m, S.priceAt C a J (f x m) w ∂World.law k K := by
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun m _ =>
      S.price_int C a J (f x m))]
    exact Finset.sum_congr rfl fun x _ => S.price_sum C a J (f x)
  refine he.le.trans ?_
  let b := ‖fee K S.B‖^2*D*(k:ℝ)^3*load q k
  have hn (w) : 0 ≤ ∑ x, ∑ m, S.priceAt C a J (f x m) w :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => S.price_nn C a J _ _
  have hb (w) : (∑ x, ∑ m, S.priceAt C a J (f x m) w) ≤ b := by
    unfold f
    rw [aPrice]
    exact (mul_le_mul_of_nonneg_left ((h p w I J c e hne).1 _) (sq_nonneg _)).trans_eq
      (by unfold b; ring)
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall hn) (integrable_const b)
    (Filter.Eventually.of_forall hb)).trans_eq (by simp [b])

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
