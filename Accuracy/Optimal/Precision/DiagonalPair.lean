import Accuracy.Optimal.Precision.DiagonalCut
import Accuracy.Optimal.Precision.AfterA

/-!
# The surviving term in the BA overlap

The earlier A transfer is summed with its link coefficients before any
norm estimate. This order keeps the full matrix bound on the prior.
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

variable {u v : S.Evidence C a → ℂ} (t : Fin q)

theorem pair_diagonal
    (hu : (S.law C a F).filtration.Past 0 u)
    (hv : (S.law C a F).filtration.Past 0 v) :
    overlap u (S.aDiagonal C a F 0 1 v t) =
      ((k:ℂ)⁻¹)^5 * ∑ b, ∑ g,
        overlap u (S.rebate C a F t g b *ᵥ S.linked C a b t v) := by
  have ha (i j : Pair k) :=
    S.aFree_past C a F 0 1 i j (Finset.Iic t) v (by decide) (t := atB t)
      (fun r hr => timeA_earlier r t (Finset.mem_Iic.mp hr)) hv
  have hc (i j g : Pair k) :=
    S.overlap_mixed C a F i j t g (hu.mono (Nat.zero_le _)) (ha i j)
  simp only [aDiagonal,rowB,Matrix.smul_mulVec,Matrix.sum_mulVec,
    overlap_smul_right,overlap_sum_right,hc,Finset.mul_sum]
  rw [cross_sums]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => ?_
  rw [← S.linked_eq C a b t v]
  simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,overlap_sum_right,overlap_smul_right,
    Finset.mul_sum,diagonalCoef]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pair_ba
    (hu : (S.law C a F).filtration.Past 0 u)
    (hv : (S.law C a F).filtration.Past 0 v) :
    overlap u (S.pathA C a F 0 1 v) =
      ∑ t, ((k:ℂ)⁻¹)^5 * ∑ b, ∑ g,
        overlap u (S.rebate C a F t g b *ᵥ S.linked C a b t v) := by
  have H := hu.orthogonal (S.ba_future C a F 0 1 v (by decide) hv)
  rw [overlap_sub_right,sub_eq_zero,overlap_sum_right] at H
  exact H.trans (Finset.sum_congr rfl fun r _ => S.pair_diagonal C a F r hu hv)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
