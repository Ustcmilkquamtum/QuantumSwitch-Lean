import Accuracy.Optimal.Precision.AfterRows

/-!
# Branches with a V_B derivative strictly before the B mark
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem exchange_ends {I J X Y Z : Type} [AddCommMonoid Z]
    (u : Finset I) (v : Finset J) (s : Finset X) (t : Finset Y)
    (f : I → J → X → Y → Z) :
    (∑ i ∈ u, ∑ j ∈ v, ∑ x ∈ s, ∑ y ∈ t, f i j x y) =
      ∑ y ∈ t, ∑ j ∈ v, ∑ x ∈ s, ∑ i ∈ u, f i j x y := by
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (v : S.Evidence C a → ℂ) (t : Fin q)

def earlyB (t : Fin q) :=
  ((k:ℂ)⁻¹)^2 • ∑ l, ∑ m, S.atomB C a c e t l m *ᵥ
    S.wFree C a F c e l m (Finset.Iic t) (Finset.Iio t) v

theorem earlyB_eq :
    S.earlyB C a F c e v t =
      ((k:ℂ)⁻¹)^2 • ∑ r ∈ Finset.Iio t, ∑ m,
        S.orderAt C a c e m (S.deltaB C a F c e r m *ᵥ v) t := by
  simp only [earlyB,wFree,bFree,uFree,Matrix.mulVec_sum,orderAt,orderTerm,← Matrix.mulVec_mulVec]
  congr 1
  exact exchange_ends _ _ _ _ (fun l m s r =>
    S.atomB C a c e t l m *ᵥ (S.rowA C a c e s l *ᵥ (S.deltaB C a F c e r m *ᵥ v)))

theorem earlyB_last (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atB t) (S.earlyB C a F c e v t) := by
  apply Filtration.Last.scale
  exact Filtration.Last.sum _ fun l _ => Filtration.Last.sum _ fun m _ =>
    (S.mark_right C a F c e t l m 1 h).new (S.wFree_before C a F c e l m v h t hv)

theorem lastB_last (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atB t) (S.lastB C a F c e v t) := by
  apply Filtration.Last.scale
  exact Filtration.Last.sum _ fun m _ =>
    (S.deltaB_mark C a F c e t m h).new (S.ordered_past C a F c e m _ v h
      (fun i hi => timeB_strict i t (Finset.mem_Iio.mp hi)) hv)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
