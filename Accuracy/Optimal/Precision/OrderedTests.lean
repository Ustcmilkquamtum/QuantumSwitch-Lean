import Accuracy.Optimal.Precision.DirectWeights

/-!
# Positive tests for the two ordered rows

Both arrays can be stopped on an arbitrary set of last positions.
Earlier A marks can be extended to the full list inside the test.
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

variable (v : S.Evidence C a → ℂ)
    (hc : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v)

include hc hv

theorem u_before :
    (S.law C a F).filtration.Past (atB s)
      (S.uFree C a c e l (Finset.Iic s) v) :=
  S.uFree_past C a F c e l (Finset.Iic s) v hc
    (fun _ ht => timeA_earlier _ _ (Finset.mem_Iic.mp ht)) hv

theorem a_before :
    (S.law C a F).filtration.Past (atB s)
      (S.aFree C a c e l m (Finset.Iic s) v) :=
  S.aFree_past C a F c e l m (Finset.Iic s) v hc
    (fun _ ht => timeA_earlier _ _ (Finset.mem_Iic.mp ht)) hv

theorem u_after :
    (S.law C a F).filtration.Future (atB s+1)
      (S.uFree C a c e l Finset.univ v - S.uFree C a c e l (Finset.Iic s) v) := by
  rw [uFree,uFree,OrderSplit.after s,add_sub_cancel_left]
  exact Filtration.Future.sum _ fun i hi =>
    ((S.rowA_mark C a F c e i l hc).new (hv.mono (Nat.zero_le _))).zero.mono
      (timeB_earlier _ _ (Finset.mem_Ioi.mp hi))

theorem a_after :
    (S.law C a F).filtration.Future (atB s+1)
      (S.aFree C a c e l m Finset.univ v - S.aFree C a c e l m (Finset.Iic s) v) := by
  rw [aFree,aFree,OrderSplit.after s,add_sub_cancel_left]
  exact Filtration.Future.sum _ fun i hi =>
    ((S.mark_left C a F c e i l m 1 hc).new (hv.mono (Nat.zero_le _))).zero.mono
      (timeB_earlier _ _ (Finset.mem_Ioi.mp hi))

theorem u_extend :
    S.atX C a s (fun i => S.uFree C a c e i (Finset.Iic s) v) ≤
      S.atX C a s (fun i => S.uFree C a c e i Finset.univ v) :=
  Filtration.extend_pair (S.Bline_local C a F s 0) (S.Bline_nonneg C a s 0)
    (fun i => (S.u_before C a F c e s i v hc hv).mono (Nat.le_succ _))
    (fun i => S.u_after C a F c e s i v hc hv)

theorem a_extend :
    S.sideBill C a s (fun i => S.aFree C a c e i m (Finset.Iic s) v) ≤
      S.sideBill C a s (fun i => S.aFree C a c e i m Finset.univ v) := by
  have hp (i) := (S.a_before C a F c e s i m v hc hv).mono (Nat.le_succ _)
  have he (i) := S.a_after C a F c e s i m v hc hv
  refine add_le_add ?_ ?_
  · exact Filtration.extend_pair (S.Bline_local C a F s 0) (S.Bline_nonneg C a s 0) hp he
  · exact Finset.sum_le_sum fun i _ => Filtration.extend_ref
      (S.refB_local C a F s) (S.refB_nonneg C a s) (hp i) (he i)

theorem ordered_last :
    (S.law C a F).filtration.Last (atB s)
      ((k:ℂ)⁻¹ • ∑ i, S.atomB C a c e s i m *ᵥ
        S.uFree C a c e i (Finset.Iic s) v) :=
  (Filtration.Last.sum _ (fun i _ => (S.mark_right C a F c e s i m 1 hc).new
    (S.u_before C a F c e s i v hc hv))).scale _

theorem reversed_last :
    (S.law C a F).filtration.Last (atB s)
      ((k:ℂ)⁻¹ • ∑ i, S.rowB C a c e s i *ᵥ
        S.aFree C a c e i m (Finset.Iic s) v) :=
  (Filtration.Last.sum _ (fun i _ => (S.rowB_mark C a F c e s i hc).new
    (S.a_before C a F c e s i m v hc hv))).scale _

variable (I : Finset (Fin q)) {D : ℝ} (hD : 1 ≤ D) (h : S.BLocal C a D)

include hD h

theorem ordered_tests :
    (∑ m, weight (S.orderedFree C a c e m I v)) ≤
      D/k * ∑ t ∈ I, S.atX C a t (fun i => S.uFree C a c e i Finset.univ v) := by
  unfold orderedFree
  rw [row_weight atB_inj (F := (S.law C a F).filtration)
    (fun m t _ => S.ordered_last C a F c e t m v hc hv),Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  exact (h.free c e t _ hc).trans
    (mul_le_mul_of_nonneg_left (S.u_extend C a F c e t v hc hv) (by positivity))

theorem reverse_tests :
    (∑ m, weight (S.reverseFree C a c e m I v)) ≤ D/(k:ℝ)^4 *
      ∑ t ∈ I, ∑ m, S.sideBill C a t (fun i => S.aFree C a c e i m Finset.univ v) := by
  unfold reverseFree
  rw [row_weight atB_inj (F := (S.law C a F).filtration)
    (fun m t _ => S.reversed_last C a F c e t m v hc hv),Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  exact (h.single F c e t _ hc (fun i => S.a_before C a F c e t i m v hc hv)).trans
    (mul_le_mul_of_nonneg_left (S.a_extend C a F c e t m v hc hv) (by positivity))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
