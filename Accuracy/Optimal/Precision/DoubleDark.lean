import Accuracy.Optimal.Precision.DirectWeights

/-!
# Splitting the row with the dark derivative

The omitted endpoint is the part of the later derivative row at that
position. Terms whose final A mark is later still have zero pullback.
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

def frontDark (s : Fin q) :=
  S.rowA C a c e s l *ᵥ S.bFree C a F c e m (Finset.Iio s) v

def backDark (s : Fin q) :=
  S.deltaB C a F c e s m *ᵥ S.uFree C a c e l (Finset.Iic s) v

theorem split_w :
    S.wFree C a F c e l m Finset.univ Finset.univ v =
      (∑ s, S.frontDark C a F c e l m v s) + ∑ s, S.backDark C a F c e l m v s := by
  have he (s : Fin q) :
      S.bFree C a F c e m Finset.univ v =
        S.bFree C a F c e m (Finset.Iio s) v + S.bFree C a F c e m (Finset.Ici s) v :=
    OrderSplit.before s _
  unfold wFree uFree
  have hh (s : Fin q) :
      S.rowA C a c e s l *ᵥ S.bFree C a F c e m Finset.univ v =
        S.frontDark C a F c e l m v s +
        S.rowA C a c e s l *ᵥ S.bFree C a F c e m (Finset.Ici s) v := by
    rw [he s,Matrix.mulVec_add]
    rfl
  simp only [hh,Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [backDark,bFree,uFree,Matrix.mulVec_sum]
  rw [OrderSplit.swap_le]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r hr => ?_
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact congrArg (· *ᵥ v) (S.rowAB C a F c e i l r (dB (World.B K) F c e m)
    (Finset.mem_Ici.mp hr))

variable (hc : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v)

include hc hv

theorem frontDark_last :
    (S.law C a F).filtration.Last (atA s) (S.frontDark C a F c e l m v s) :=
  (S.rowA_mark C a F c e s l hc).new
    (S.bFree_past C a F c e m _ v hc (fun _ hi => timeB_earlier _ _ (Finset.mem_Iio.mp hi)) hv)

theorem backDark_last :
    (S.law C a F).filtration.Last (atB s) (S.backDark C a F c e l m v s) :=
  (S.deltaB_mark C a F c e s m hc).new
    (S.uFree_past C a F c e l _ v hc (fun _ hi => timeA_earlier _ _ (Finset.mem_Iic.mp hi)) hv)

theorem future_dark :
    (S.law C a F).filtration.Future (atA s+1)
      (S.bFree C a F c e m Finset.univ v - S.bFree C a F c e m (Finset.Iio s) v) := by
  rw [bFree,bFree,OrderSplit.before s,add_sub_cancel_left]
  exact Filtration.Future.sum _ fun r hr =>
    ((S.deltaB_mark C a F c e r m hc).new (hv.mono (Nat.zero_le _))).zero.mono
      (timeA_earlier _ _ (Finset.mem_Ici.mp hr))

theorem w_term_future (t : Fin q) (ht : t < s) :
    (S.law C a F).filtration.Future (atB t+1)
      (S.rowA C a c e s l *ᵥ S.bFree C a F c e m Finset.univ v) := by
  have h0 := S.future_dark C a F c e s m v hc hv
  have h1 := (S.rowA_mark C a F c e s l hc).after.future le_rfl h0
  have h2 := (S.frontDark_last C a F c e s l m v hc hv).zero
  have ht' := timeB_earlier t s ht
  have he := (h1.mono (show atB t + 1 ≤ atA s + 1 by omega)).add (h2.mono ht')
  rw [Matrix.mulVec_sub] at he
  simpa only [frontDark,sub_add_cancel] using he

theorem w_past_future :
    (S.law C a F).filtration.Future (atB s+1)
      (S.wFree C a F c e l m Finset.univ Finset.univ v -
       S.backDark C a F c e l m v s -
       S.wFree C a F c e l m (Finset.Iic s) (Finset.Iio s) v) := by
  have he (i r : Fin q) (hi : i ≤ s) (hr : s ≤ r) :
      S.rowA C a c e i l *ᵥ (S.deltaB C a F c e r m *ᵥ v) =
        S.deltaB C a F c e r m *ᵥ (S.rowA C a c e i l *ᵥ v) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ v) (S.rowAB C a F c e i l r (dB (World.B K) F c e m) (hi.trans hr))
  have hu (i : Fin q) (hi : i ∈ Finset.Iic s) :
      S.rowA C a c e i l *ᵥ S.bFree C a F c e m Finset.univ v =
      S.rowA C a c e i l *ᵥ S.bFree C a F c e m (Finset.Iio s) v +
        S.deltaB C a F c e s m *ᵥ (S.rowA C a c e i l *ᵥ v) +
        ∑ r ∈ Finset.Ioi s, S.deltaB C a F c e r m *ᵥ (S.rowA C a c e i l *ᵥ v) := by
    rw [bFree,OrderSplit.all s,Matrix.mulVec_add,Matrix.mulVec_add]
    simp only [bFree,Matrix.mulVec_sum]
    rw [he i s (Finset.mem_Iic.mp hi) le_rfl]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun r hr =>
      he i r (Finset.mem_Iic.mp hi) (Finset.mem_Ioi.mp hr).le)
  rw [wFree,uFree,OrderSplit.after s,Finset.sum_congr rfl hu,
    Finset.sum_add_distrib,Finset.sum_add_distrib,backDark,uFree,Matrix.mulVec_sum,wFree,uFree]
  have cut {X : Type} [AddCommGroup X] (a b c d : X) :
      a+b+c+d-b-a = c+d := by abel
  rw [cut]
  refine Filtration.Future.add (Filtration.Future.sum _ fun i hi =>
    Filtration.Future.sum _ fun r hr => ?_) (Filtration.Future.sum _
      fun i hi => S.w_term_future C a F c e i l m v hc hv s (Finset.mem_Ioi.mp hi))
  exact ((S.deltaB_mark C a F c e r m hc).new
    (((S.rowA_mark C a F c e i l hc).new (hv.mono (Nat.zero_le _))).next.mono
      (timeA_earlier _ _ ((Finset.mem_Iic.mp hi).trans (Finset.mem_Ioi.mp hr).le)))).zero.mono
      (timeB_strict _ _ (Finset.mem_Ioi.mp hr))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
