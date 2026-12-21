import Accuracy.Optimal.Precision.TimeRows
import Accuracy.Optimal.Precision.SlotSums

/-!
# Last positions before and after an ordered row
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

variable (I : Finset (Fin q)) (v : S.Evidence C a → ℂ)

def orderAt (t : Fin q) :=
  ∑ s ∈ Finset.Iic t, ∑ l, S.orderTerm C a c e s l m t *ᵥ v

def reverseAt (t : Fin q) :=
  ∑ s ∈ Finset.Iic t, ∑ l, S.reverseTerm C a c e s l m t *ᵥ v

theorem ordered_as :
    S.orderedFree C a c e m I v =
      (k:ℂ)⁻¹ • ∑ t ∈ I, S.orderAt C a c e m v t := by
  simp only [orderedFree,orderAt,orderTerm,← Matrix.mulVec_mulVec,uFree,
    Matrix.mulVec_sum,← Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem reverse_as :
    S.reverseFree C a c e m I v =
      (k:ℂ)⁻¹ • ∑ t ∈ I, S.reverseAt C a c e m v t := by
  simp only [reverseFree,reverseAt,reverseTerm,← Matrix.mulVec_mulVec,aFree,
    Matrix.mulVec_sum,← Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem orderAt_last (h : c ≠ e) (t : Fin q) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atB t) (S.orderAt C a c e m v t) := by
  refine Filtration.Last.sum _ fun i hi => Filtration.Last.sum _ fun l _ => ?_
  rw [orderTerm,← Matrix.mulVec_mulVec]
  exact (S.mark_right C a F c e t l m 1 h).new
    (((S.rowA_mark C a F c e i l h).new (hv.mono (Nat.zero_le _))).next.mono
      (timeA_earlier i t (Finset.mem_Iic.mp hi)))

theorem reverseAt_last (h : c ≠ e) (t : Fin q) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atB t) (S.reverseAt C a c e m v t) := by
  refine Filtration.Last.sum _ fun i hi => Filtration.Last.sum _ fun l _ => ?_
  rw [reverseTerm,← Matrix.mulVec_mulVec]
  exact (S.rowB_mark C a F c e t l h).new
    (((S.mark_left C a F c e i l m 1 h).new (hv.mono (Nat.zero_le _))).next.mono
      (timeA_earlier i t (Finset.mem_Iic.mp hi)))

theorem ordered_past (h : c ≠ e) {t : ℕ} (hi : ∀ i ∈ I, atB i < t)
    (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Past t (S.orderedFree C a c e m I v) := by
  rw [ordered_as]
  exact (Filtration.Past.sum _ (fun i he =>
    (S.orderAt_last C a F c e m v h i hv).next.mono (hi i he))).scale _

theorem reverse_past (h : c ≠ e) {t : ℕ} (hi : ∀ i ∈ I, atB i < t)
    (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Past t (S.reverseFree C a c e m I v) := by
  rw [reverse_as]
  exact (Filtration.Past.sum _ (fun i he =>
    (S.reverseAt_last C a F c e m v h i hv).next.mono (hi i he))).scale _

theorem ordered_action :
    S.full C a ((S.paid C a c e).ordered m) *ᵥ v =
      (k:ℂ)⁻¹ • S.orderedFree C a c e m Finset.univ v := by
  rw [full_ordered,ordered_as,smul_smul,pow_two]
  simp only [Matrix.smul_mulVec,Matrix.sum_mulVec,orderAt]

theorem reverse_action :
    S.full C a ((S.paid C a c e).reverse m) *ᵥ v =
      (k:ℂ)⁻¹ • S.reverseFree C a c e m Finset.univ v := by
  rw [full_reverse,reverse_as,smul_smul,pow_two]
  simp only [Matrix.smul_mulVec,Matrix.sum_mulVec,reverseAt]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
