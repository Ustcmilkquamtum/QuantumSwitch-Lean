import Accuracy.Optimal.Precision.FirstU
import Accuracy.Optimal.Precision.AfterRows

/-!
# The same-call derivative with its exact compensating term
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

def bDiagonal (t : Fin q) :=
  ∑ m, S.orderAt C a c e m (S.deltaB C a F c e t m *ᵥ v) t

def paired (t : Fin q) :=
  (k:ℂ)⁻¹ • ∑ l, S.defect C a F c e t l *ᵥ S.uFree C a c e l (Finset.Iic t) v

theorem pair_formula (h : s ≤ t) :
    S.defect C a F c e t l *ᵥ (S.rowA C a c e s l *ᵥ v) =
      S.rowA C a c e s l *ᵥ (S.deltaU C a F c e t l *ᵥ v) -
      (k:ℂ)⁻¹ • ∑ m, S.orderTerm C a c e s l m t *ᵥ (S.deltaB C a F c e t m *ᵥ v) := by
  rw [Matrix.mulVec_mulVec,← row_defect _ _ _ _ _ _ _ _ _ h,← Matrix.mulVec_mulVec,
    defect,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.sum_mulVec,
    Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_sum]
  refine congrArg₂ (· - ·) rfl ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  change S.rowA C a c e s l *ᵥ ((S.atomB C a c e t l m * _) *ᵥ v) = _
  rw [← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,rowA_commute,orderTerm]

theorem pair_eq :
    S.paired C a F c e v t =
      (k:ℂ)⁻¹ • S.usualU C a F c e v t - ((k:ℂ)⁻¹)^2 • S.bDiagonal C a F c e v t := by
  unfold paired usualU bDiagonal orderAt
  simp only [uFree,Matrix.mulVec_sum]
  rw [Finset.sum_comm]
  rw [pow_two,← smul_smul,← smul_sub]
  congr 1
  conv => rhs; rhs; arg 2; rw [Finset.sum_comm]
  rw [Finset.smul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  conv => rhs; rhs; arg 2; rw [Finset.sum_comm]
  rw [Finset.smul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ =>
    S.pair_formula C a F c e s l v t (Finset.mem_Iic.mp hs)

theorem paired_last (h : c ≠ e) (hv : (S.law C a F).filtration.Past 0 v) :
    (S.law C a F).filtration.Last (atB t) (S.paired C a F c e v t) := by
  apply Filtration.Last.scale
  exact Filtration.Last.sum _ fun i _ =>
    (S.defect_mark C a F c e t i).new (S.uFree_past C a F c e i _ v h
      (fun s hs => timeA_earlier s t (Finset.mem_Iic.mp hs)) hv)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
