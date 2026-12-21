import Accuracy.Optimal.Precision.EarlyA
import Accuracy.Optimal.Precision.VanishAB

/-!
# Decomposition of the reverse ordered action

All terms except the B derivative at the marked site have zero matrix
element against the ordinary run.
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

variable (v : S.Evidence C a → ℂ) (t : Fin q)

def laterA (t : Fin q) :=
  (k:ℂ)⁻¹ • ∑ m, S.deltaFirst C a F c e t m *ᵥ
    S.reverseFree C a c e m (Finset.Iio t) v

def laterB (t : Fin q) :=
  (k:ℂ)⁻¹ • ∑ m, S.deltaLast C a F c e t m *ᵥ
    S.reverseFree C a c e m (Finset.Iio t) v

theorem lastA_eq :
    S.lastA C a F c e v t = S.laterA C a F c e v t + S.laterB C a F c e v t := by
  simp only [lastA,laterA,laterB,differences,Matrix.add_mulVec,Finset.sum_add_distrib,smul_add]

theorem laterA_last (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atA t) (S.laterA C a F c e v t) := by
  apply Filtration.Last.scale
  exact Filtration.Last.sum _ fun m _ =>
    (S.deltaFirst_mark C a F c e t m).new (S.reverse_past C a F c e m _ v h
      (fun i hi => timeB_earlier i t (Finset.mem_Iio.mp hi)) hv)

theorem laterB_last (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atB t) (S.laterB C a F c e v t) := by
  apply Filtration.Last.scale
  exact Filtration.Last.sum _ fun m _ =>
    (S.deltaLast_mark C a F c e t m h).new (S.reverse_past C a F c e m _ v h
      (fun i hi => timeB_strict i t (Finset.mem_Iio.mp hi)) hv)

theorem reverseAt_add (u : S.Evidence C a → ℂ) :
    S.reverseAt C a c e m (v+u) t =
      S.reverseAt C a c e m v t + S.reverseAt C a c e m u t := by
  simp only [reverseAt,Matrix.mulVec_add,Finset.sum_add_distrib]

theorem reverseAt_sum {I : Type} (D : Finset I) (f : I → S.Evidence C a → ℂ) :
    S.reverseAt C a c e m (∑ i ∈ D, f i) t =
      ∑ i ∈ D, S.reverseAt C a c e m (f i) t := by
  simp only [reverseAt,Matrix.mulVec_sum]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem before_and_at :
    ((k:ℂ)⁻¹)^2 • (∑ r ∈ Finset.Iic t, ∑ m,
      S.reverseAt C a c e m (S.differences C a F c e m r *ᵥ v) t) =
      S.earlyA C a F c e v t + S.aDiagonal C a F c e v t := by
  rw [earlyA_eq,diagonal_eq,← smul_add,← Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have he : Finset.Iic t = insert t (Finset.Iio t) := by ext; simp [le_iff_eq_or_lt]
  rw [he,Finset.sum_insert (by simp),add_comm,preD,reverseAt_add,reverseAt_sum,
    differences,Matrix.add_mulVec,reverseAt_add,add_assoc]

theorem all_ba :
    S.pathA C a F c e v =
      ((∑ t, S.earlyA C a F c e v t) + ∑ t, S.laterA C a F c e v t) +
      (∑ t, S.laterB C a F c e v t) + ∑ t, S.aDiagonal C a F c e v t := by
  rw [pathA_split,Finset.smul_sum]
  simp only [before_and_at,lastA_eq,Finset.sum_add_distrib]
  abel

theorem ba_future (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Future 0 (S.pathA C a F c e v -
      ∑ t, S.aDiagonal C a F c e v t) := by
  rw [all_ba,add_sub_cancel_right]
  refine Filtration.Future.add (Filtration.Future.add ?_ ?_) ?_
  · exact Filtration.Future.sum _ fun t _ =>
      (S.earlyA_last C a F c e v t h hv).zero.mono (Nat.zero_le _)
  · exact Filtration.Future.sum _ fun t _ =>
      (S.laterA_last C a F c e v t h hv).zero.mono (Nat.zero_le _)
  · exact Filtration.Future.sum _ fun t _ =>
      (S.laterB_last C a F c e v t h hv).zero.mono (Nat.zero_le _)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
