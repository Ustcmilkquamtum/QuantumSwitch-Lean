import Accuracy.Optimal.Precision.PairAB
import Accuracy.Optimal.Precision.EarlyB

/-!
# Exact cancellation of the full AB matrix element

The equality holds at each value of the Haar parameters. The bra may
come from a different input of the same adaptive circuit.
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

open MeasureTheory

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (v : S.Evidence C a → ℂ)

def abAtB (t : Fin q) :=
  S.paired C a F c e v t - S.earlyB C a F c e v t - S.lastB C a F c e v t

theorem b_early_split :
    S.pathB C a F c e v =
      (∑ t, S.earlyB C a F c e v t) + ((k:ℂ)⁻¹)^2 • (∑ t, S.bDiagonal C a F c e v t) +
      ∑ r, S.lastB C a F c e v r := by
  rw [pathB_split]
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [earlyB_eq,← Finset.smul_sum,← smul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : Finset.Iic t = insert t (Finset.Iio t) := by ext; simp [le_iff_eq_or_lt]
  rw [h,Finset.sum_insert (by simp),add_comm]
  rfl

theorem all_ab :
    S.pathU C a F c e v - S.pathB C a F c e v =
      (∑ s, S.firstU C a F c e v s) + ∑ t, S.abAtB C a F c e v t := by
  rw [pathU_split,b_early_split]
  simp only [abAtB,pair_eq,Finset.sum_sub_distrib,← Finset.smul_sum]
  abel

theorem abAtB_last (t : Fin q) (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atB t) (S.abAtB C a F c e v t) :=
  ((S.paired_last C a F c e v t h hv).sub
    (S.earlyB_last C a F c e v t h hv)).sub (S.lastB_last C a F c e v t h hv)

theorem ab_future (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Future 0
      (S.pathU C a F c e v - S.pathB C a F c e v) := by
  rw [all_ab]
  exact (Filtration.Future.sum _ fun i _ =>
    (S.firstU_last C a F c e i v h hv).zero.mono (Nat.zero_le _)).add
      (Filtration.Future.sum _ fun i _ =>
        (S.abAtB_last C a F c e v i h hv).zero.mono (Nat.zero_le _))

theorem vanishing (p r : Trial K) (h : c ≠ e) :
    (S.packet C a p).field.duet
      ((S.packet C a r).ab c e (S.paid C a c e).single (S.paid C a c e).ordered) = 0 := by
  have hh (w : World k K) :
      overlap ((S.packet C a p).field w)
        ((S.packet C a r).ab c e (S.paid C a c e).single (S.paid C a c e).ordered w) = 0 := by
    rw [path_ab]
    exact (S.state_initial C a (frames w) p).orthogonal
      (S.ab_future C a (frames w) c e _ h (S.state_initial C a (frames w) r))
  simp only [Film.duet,hh,integral_zero]

theorem full_zero :
    ((S.capture C a).run S.G S.O a 0 0).field.duet
      ((S.capture C a).actionAB S.G S.O a (S.paid C a 0 1) 0 1) = 0 :=
  S.vanishing C a 0 1 (a,0,0) (a,0,1) (by decide)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
