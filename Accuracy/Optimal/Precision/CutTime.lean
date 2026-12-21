import Accuracy.Optimal.Precision.CutRows

/-! # What can be extended beyond the current B test -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

theorem OrderSplit.bounded {q : ℕ} {X : Type} [AddCommMonoid X]
    (I : Finset (Fin q)) (t : Fin q) (f : Fin q → X) :
    (∑ i ∈ I, f i) = (∑ i ∈ I ∩ Finset.Iic t, f i) + ∑ i ∈ I ∩ Finset.Ioi t, f i := by
  have hl : I ∩ Finset.Iic t = I.filter (fun i => i ≤ t) := by ext; simp
  have hr : I ∩ Finset.Ioi t = I.filter (fun i => ¬ i ≤ t) := by ext; simp
  rw [hl,hr,Finset.sum_filter_add_sum_filter_not]

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (p : Trial K) (I : Finset (Fin q)) (t : Fin q)
    {V : CMatrix (Tape k q)} {M N : ℝ} (hc : c ≠ e)
    (f : S.HasFront C a V M) (b : S.HasBack C a V N)

include hc

theorem current_past :
    (S.law C a F).filtration.Past (atB t+1)
      (S.currentA C a F c e (S.state C a F p) I t l) := by
  apply Filtration.Past.mono _ (Nat.le_succ _)
  apply Filtration.Past.scale
  exact Filtration.Past.sum _ fun i hi => Filtration.Past.sum _ fun j _ =>
    (S.mark_left C a F c e i l j 1 hc).after.past
      (timeA_earlier _ _ (Finset.mem_Iic.mp (Finset.mem_inter.mp hi).2))
      (S.preD_past C a F c e j _ t hc (S.state_initial C a F p))

include b

theorem complete_future (hi : I ⊆ Finset.Iic t) :
    (S.law C a F).filtration.Future (atB t+1)
      (S.completedA C a F c e (S.state C a F p) I l -
       S.backLast C a F c e (S.state C a F p) I t l -
       S.currentA C a F c e (S.state C a F p) I t l) := by
  have he {X : Type} [AddCommGroup X] (a b c d : X) :
      a+b+c+d-b-a = c+d := by abel
  rw [complete_split _ _ _ _ _ _ _ _ _ _ hi,he]
  exact (Filtration.Future.sum _ fun r hr => (b.first p F c e hc I r l).zero.mono
    (timeB_earlier _ _ (Finset.mem_Ioi.mp hr))).add
    (Filtration.Future.sum _ fun r hr => (b.last p F c e hc I r l).zero.mono
      (timeB_strict _ _ (Finset.mem_Ioi.mp hr)))

include f

theorem off_past :
    (S.law C a F).filtration.Past (atB t+1)
      (S.offA C a F c e (S.state C a F p) I t l) := by
  apply Filtration.Past.mono _ (Nat.le_succ _)
  exact ((Filtration.Past.sum _ fun i hi => (f.last p F c e hc i l).next.mono
    (timeA_earlier _ _ (Finset.mem_Iic.mp (Finset.mem_inter.mp hi).2))).add
      (Filtration.Past.sum _ fun r hr => (b.first p F c e hc I r l).next.mono
        (timeA_earlier _ _ (Finset.mem_Iic.mp hr)))).add
    (Filtration.Past.sum _ fun r hr => (b.last p F c e hc I r l).next.mono
      (timeB_strict _ _ (Finset.mem_Iio.mp hr)))

theorem off_future :
    (S.law C a F).filtration.Future (atB t+1)
      (S.fullOff C a F c e (S.state C a F p) I l -
       S.backLast C a F c e (S.state C a F p) I t l -
       S.offA C a F c e (S.state C a F p) I t l) := by
  have he {X : Type} [AddCommGroup X] (a b c d e f g : X) :
      ((a+b)+(c+d)+(e+f+g))-f-(a+c+e) = b+d+g := by abel
  rw [fullOff,offA,OrderSplit.bounded I t,OrderSplit.after t,OrderSplit.all t,he]
  exact ((Filtration.Future.sum _ fun i hi => (f.last p F c e hc i l).zero.mono
    (timeB_earlier _ _ (Finset.mem_Ioi.mp (Finset.mem_inter.mp hi).2))).add
      (Filtration.Future.sum _ fun r hr => (b.first p F c e hc I r l).zero.mono
        (timeB_earlier _ _ (Finset.mem_Ioi.mp hr)))).add
    (Filtration.Future.sum _ fun r hr => (b.last p F c e hc I r l).zero.mono
      (timeB_strict _ _ (Finset.mem_Ioi.mp hr)))

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
