import Accuracy.Optimal.Precision.OrderOrbit

/-!
# The part whose derivative is later than the ordered pair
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

theorem cross_sums {I J X Y Z : Type} [AddCommMonoid Z]
    (u : Finset I) (v : Finset J) (s : Finset X) (t : Finset Y)
    (f : I → J → X → Y → Z) :
    (∑ i ∈ u, ∑ j ∈ v, ∑ x ∈ s, ∑ y ∈ t, f i j x y) =
      ∑ y ∈ t, ∑ x ∈ s, ∑ i ∈ u, ∑ j ∈ v, f i j x y := by
  conv => rhs; rw [Finset.sum_comm]
  have h (i) : (∑ j ∈ v, ∑ x ∈ s, ∑ y ∈ t, f i j x y) =
      ∑ x ∈ s, ∑ j ∈ v, ∑ y ∈ t, f i j x y := Finset.sum_comm
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (v : S.Evidence C a → ℂ)

def lastB (r : Fin q) :=
  (k:ℂ)⁻¹ • ∑ m, S.deltaB C a F c e r m *ᵥ S.orderedFree C a c e m (Finset.Iio r) v

def lastA (r : Fin q) :=
  (k:ℂ)⁻¹ • ∑ m, S.differences C a F c e m r *ᵥ S.reverseFree C a c e m (Finset.Iio r) v

theorem lateB :
    ((k:ℂ)⁻¹)^2 • (∑ t, ∑ r ∈ Finset.Ioi t, ∑ m,
      S.orderAt C a c e m (S.deltaB C a F c e r m *ᵥ v) t) =
      ∑ r, S.lastB C a F c e v r := by
  rw [OrderSplit.swap]
  simp only [lastB,ordered_as,Matrix.mulVec_smul,Matrix.mulVec_sum,
    ← Finset.smul_sum,smul_smul,pow_two]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun m _ =>
    S.order_shift C a F c e m t r v (Finset.mem_Iio.mp ht)

theorem lateA :
    ((k:ℂ)⁻¹)^2 • (∑ t, ∑ r ∈ Finset.Ioi t, ∑ m,
      S.reverseAt C a c e m (S.differences C a F c e m r *ᵥ v) t) =
      ∑ r, S.lastA C a F c e v r := by
  rw [OrderSplit.swap]
  simp only [lastA,reverse_as,Matrix.mulVec_smul,Matrix.mulVec_sum,
    ← Finset.smul_sum,smul_smul,pow_two]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun m _ =>
    S.reverse_shift C a F c e m t r v (Finset.mem_Iio.mp ht)

theorem pathB_split :
    S.pathB C a F c e v =
      ((k:ℂ)⁻¹)^2 • (∑ t, ∑ r ∈ Finset.Iic t, ∑ m,
        S.orderAt C a c e m (S.deltaB C a F c e r m *ᵥ v) t) +
      ∑ r, S.lastB C a F c e v r := by
  rw [← lateB,← smul_add,← Finset.sum_add_distrib,pathB]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := OrderSplit.after t (fun r => ∑ m,
    S.orderAt C a c e m (S.deltaB C a F c e r m *ᵥ v) t)
  rw [← h]
  simp only [orderAt,Matrix.mulVec_sum]
  exact cross_sums _ _ _ _ (fun s l m r =>
    S.orderTerm C a c e s l m t *ᵥ (S.deltaB C a F c e r m *ᵥ v))

theorem pathA_split :
    S.pathA C a F c e v =
      ((k:ℂ)⁻¹)^2 • (∑ t, ∑ r ∈ Finset.Iic t, ∑ m,
        S.reverseAt C a c e m (S.differences C a F c e m r *ᵥ v) t) +
      ∑ r, S.lastA C a F c e v r := by
  rw [← lateA,← smul_add,← Finset.sum_add_distrib,pathA]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := OrderSplit.after t (fun r => ∑ m,
    S.reverseAt C a c e m (S.differences C a F c e m r *ᵥ v) t)
  rw [← h]
  simp only [reverseAt,Matrix.mulVec_sum]
  exact cross_sums _ _ _ _ (fun s l m r =>
    S.reverseTerm C a c e s l m t *ᵥ (S.differences C a F c e m r *ᵥ v))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
