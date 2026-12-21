import Accuracy.Optimal.Precision.OrderRows

/-!
# Moving a later inserted derivative to the outside of an ordered row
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

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (t r : Fin q)

theorem order_later (hs : s ≤ t) (ht : t < r) :
    S.orderTerm C a c e s l m t * S.deltaB C a F c e r m =
      S.deltaB C a F c e r m * S.orderTerm C a c e s l m t := by
  have hr : S.rowA C a c e s l * S.deltaB C a F c e r m =
      S.deltaB C a F c e r m * S.rowA C a c e s l :=
    S.rowAB C a F c e s l r _ (hs.trans ht.le)
  have ha : S.atomB C a c e t l m * S.deltaB C a F c e r m =
      S.deltaB C a F c e r m * S.atomB C a c e t l m :=
    S.markBB C a F c e t l m 1 r _ ht
  rw [orderTerm,Matrix.mul_assoc,hr,← Matrix.mul_assoc,ha,Matrix.mul_assoc]

theorem reverse_later (hs : s ≤ t) (ht : t < r) :
    S.reverseTerm C a c e s l m t * S.differences C a F c e m r =
      S.differences C a F c e m r * S.reverseTerm C a c e s l m t := by
  have hr : S.rowB C a c e t l * S.differences C a F c e m r =
      S.differences C a F c e m r * S.rowB C a c e t l := by
    rw [differences,Matrix.mul_add,Matrix.add_mul]
    exact congrArg₂ (· + ·) (S.rowBA C a F c e t l r _ ht)
      (S.rowBB C a F c e t l r _ ht)
  have ha : S.atomA C a c e s l m * S.differences C a F c e m r =
      S.differences C a F c e m r * S.atomA C a c e s l m := by
    rw [differences,Matrix.mul_add,Matrix.add_mul]
    exact congrArg₂ (· + ·) (S.markAA C a F c e s l m 1 r _ (lt_of_le_of_lt hs ht))
      (S.markAB C a F c e s l m 1 r _ (hs.trans ht.le))
  rw [reverseTerm,Matrix.mul_assoc,ha,← Matrix.mul_assoc,hr,Matrix.mul_assoc]

variable (v : S.Evidence C a → ℂ)

theorem order_shift (h : t < r) :
    S.orderAt C a c e m (S.deltaB C a F c e r m *ᵥ v) t =
      S.deltaB C a F c e r m *ᵥ S.orderAt C a c e m v t := by
  simp only [orderAt,Matrix.mulVec_sum,Matrix.mulVec_mulVec]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g _ =>
    congrArg (· *ᵥ v) (S.order_later C a F c e i g m t r (Finset.mem_Iic.mp hi) h)

theorem reverse_shift (h : t < r) :
    S.reverseAt C a c e m (S.differences C a F c e m r *ᵥ v) t =
      S.differences C a F c e m r *ᵥ S.reverseAt C a c e m v t := by
  simp only [reverseAt,Matrix.mulVec_sum,Matrix.mulVec_mulVec]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun g _ =>
    congrArg (· *ᵥ v) (S.reverse_later C a F c e i g m t r (Finset.mem_Iic.mp hi) h)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
