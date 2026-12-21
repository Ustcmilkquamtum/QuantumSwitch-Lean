import Accuracy.Optimal.Precision.EarlyB

/-!
# The compensated prefix, stopped just before a B position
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

def preD (t : Fin q) :=
  (∑ r ∈ Finset.Iio t, S.differences C a F c e m r *ᵥ v) +
    S.deltaFirst C a F c e t m *ᵥ v

def preV (t : Fin q) :=
  (k:ℂ)⁻¹ • ∑ s ∈ Finset.Iic t, ∑ m,
    S.atomA C a c e s l m *ᵥ S.preD C a F c e m v t

def earlyA (t : Fin q) :=
  (k:ℂ)⁻¹ • ∑ l, S.rowB C a c e t l *ᵥ S.preV C a F c e l v t

def aDiagonal (t : Fin q) :=
  ((k:ℂ)⁻¹)^2 • ∑ l, ∑ m, S.rowB C a c e t l *ᵥ
    (S.deltaLast C a F c e t m *ᵥ S.aFree C a c e l m (Finset.Iic t) v)

theorem preD_past (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Past (atB t) (S.preD C a F c e m v t) := by
  have hf (r : Fin q) :=
    ((S.deltaFirst_mark C a F c e r m).new (hv.mono (Nat.zero_le _))).next
  have hl (r : Fin q) :=
    ((S.deltaLast_mark C a F c e r m h).new (hv.mono (Nat.zero_le _))).next
  refine Filtration.Past.add (Filtration.Past.sum _ fun r hr => ?_) (hf t)
  have ht := Finset.mem_Iio.mp hr
  rw [differences,Matrix.add_mulVec]
  exact ((hf r).mono (timeA_earlier r t ht.le)).add ((hl r).mono (timeB_strict r t ht))

theorem preV_past (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Past (atB t) (S.preV C a F c e l v t) := by
  apply Filtration.Past.scale
  exact Filtration.Past.sum _ fun s hs => Filtration.Past.sum _ fun m _ =>
    (S.mark_left C a F c e s l m 1 h).after.past (timeA_earlier _ _ (Finset.mem_Iic.mp hs))
      (S.preD_past C a F c e m v t h hv)

theorem earlyA_last (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atB t) (S.earlyA C a F c e v t) := by
  apply Filtration.Last.scale
  exact Filtration.Last.sum _ fun l _ =>
    (S.rowB_mark C a F c e t l h).new (S.preV_past C a F c e l v t h hv)

theorem before_delta (hs : s ≤ t) :
    S.atomA C a c e s l m * S.deltaLast C a F c e t m =
      S.deltaLast C a F c e t m * S.atomA C a c e s l m :=
  S.markAB C a F c e s l m 1 t _ hs

theorem diagonal_eq :
    S.aDiagonal C a F c e v t =
      ((k:ℂ)⁻¹)^2 • (∑ m, S.reverseAt C a c e m
        (S.deltaLast C a F c e t m *ᵥ v) t) := by
  simp only [aDiagonal,aFree,Matrix.mulVec_sum,reverseAt,reverseTerm,← Matrix.mulVec_mulVec]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun l _ => ?_
  refine congrArg (S.rowB C a c e t l *ᵥ ·) ?_
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,S.before_delta C a F c e s l m t (Finset.mem_Iic.mp hs)]

theorem earlyA_eq :
    S.earlyA C a F c e v t =
      ((k:ℂ)⁻¹)^2 • ∑ m, S.reverseAt C a c e m (S.preD C a F c e m v t) t := by
  simp only [earlyA,preV,Matrix.mulVec_smul]
  rw [← Finset.smul_sum,smul_smul,← pow_two]
  refine congrArg (((k:ℂ)⁻¹)^2 • ·) ?_
  simp only [Matrix.mulVec_sum,reverseAt,reverseTerm,← Matrix.mulVec_mulVec]
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
