import Accuracy.Optimal.Precision.FrontA
import Accuracy.Optimal.Precision.BackA
import Accuracy.Optimal.Precision.InsertionPrice
import Accuracy.Optimal.Precision.LinkRows
import Accuracy.Optimal.Precision.OrderSlices

/-! # Decomposing the early derivative in the BA action -/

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

variable (v : S.Evidence C a → ℂ) (I : Finset (Fin q)) (t : Fin q)

/-- Positions of the A mark under consideration. -/
def currentA (t : Fin q) (l : Pair k) :=
  (k:ℂ)⁻¹ • ∑ s ∈ I ∩ Finset.Iic t, ∑ m,
    S.atomA C a c e s l m *ᵥ S.preD C a F c e m v t

/-- All terms except the two operations on the very same A wire. -/
def offA (t : Fin q) (l : Pair k) :=
  ((∑ s ∈ I ∩ Finset.Iic t, S.frontA C a F c e v s l) +
    ∑ r ∈ Finset.Iic t, S.backFirst C a F c e v I r l) +
    ∑ r ∈ Finset.Iio t, S.backLast C a F c e v I r l

def fullOff (l : Pair k) :=
  ((∑ s ∈ I, S.frontA C a F c e v s l) +
    ∑ r, S.backFirst C a F c e v I r l) +
    ∑ r, S.backLast C a F c e v I r l

def firstPair (s r : Fin q) :=
  (k:ℂ)⁻¹ • ∑ m, S.atomA C a c e s l m *ᵥ
    (S.deltaFirst C a F c e r m *ᵥ v)

def lastPair (s r : Fin q) :=
  (k:ℂ)⁻¹ • ∑ m, S.atomA C a c e s l m *ᵥ
    (S.deltaLast C a F c e r m *ᵥ v)

theorem derivative_pairs (J : Finset (Fin q)) :
    (k:ℂ)⁻¹ • ∑ m, S.atomA C a c e s l m *ᵥ S.freeD C a F c e m J v =
      ∑ r ∈ J, (S.firstPair C a F c e l v s r + S.lastPair C a F c e l v s r) := by
  simp only [freeD,differences,Matrix.add_mulVec,Matrix.mulVec_sum,Matrix.mulVec_add]
  rw [Finset.sum_comm,Finset.smul_sum]
  simp only [firstPair,lastPair,Finset.sum_add_distrib,smul_add]

theorem current_pairs :
    S.currentA C a F c e v I t l =
      ∑ s ∈ I ∩ Finset.Iic t,
        ((∑ r ∈ Finset.Iio t, (S.firstPair C a F c e l v s r +
           S.lastPair C a F c e l v s r)) + S.firstPair C a F c e l v s t) := by
  rw [currentA,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← derivative_pairs]
  simp only [preD,freeD,Matrix.mulVec_add,Finset.sum_add_distrib,smul_add,firstPair]

theorem off_inserted :
    S.currentA C a F c e v I t l =
      S.offA C a F c e v I t l + S.insertedA C a F c e v I t l := by
  rw [current_pairs,OrderSplit.current]
  simp only [offA,frontA,derivative_pairs]
  simp only [insertedA,diagonalA,backFirst,backLast,
    firstPair,lastPair,Finset.smul_sum]

theorem complete_pairs :
    S.completedA C a F c e v I l =
      ∑ s ∈ I, ∑ r, (S.firstPair C a F c e l v s r + S.lastPair C a F c e l v s r) := by
  rw [completedA,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => S.derivative_pairs C a F c e i l v Finset.univ

theorem complete_split (hi : I ⊆ Finset.Iic t) :
    S.completedA C a F c e v I l =
      S.currentA C a F c e v I t l + S.backLast C a F c e v I t l +
      (∑ r ∈ Finset.Ioi t, S.backFirst C a F c e v I r l) +
        (∑ r ∈ Finset.Ioi t, S.backLast C a F c e v I r l) := by
  rw [complete_pairs,OrderSplit.previous I t hi,← current_pairs]
  simp only [backLast,backFirst,firstPair,lastPair,Finset.smul_sum]

theorem current_full : S.preV C a F c e l v t = S.currentA C a F c e v Finset.univ t l := by
  simp only [preV,currentA,Finset.univ_inter]

theorem current_pair {J : Finset (Fin q)}
    (hi : I ⊆ Finset.Iio t) (hd : Disjoint I J)
    (he : I ∪ (J ∩ Finset.Iic t) = Finset.Iic t) :
    S.preV C a F c e l v t =
      S.currentA C a F c e v I t l + S.currentA C a F c e v J t l := by
  have hi' : I ⊆ Finset.Iic t := fun i h => Finset.mem_Iic.mpr (Finset.mem_Iio.mp (hi h)).le
  rw [preV,currentA,currentA,Finset.inter_eq_left.mpr hi',← smul_add,
    ← Finset.sum_union (hd.mono_right Finset.inter_subset_left),he]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
