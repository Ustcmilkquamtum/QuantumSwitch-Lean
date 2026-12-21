import Accuracy.Optimal.Precision.BellPrice.PairOp

/-! # Summing the A rows in a direction selected on the outside register -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Shared.ColumnSite

variable [NeZero k] [NeZero K]

namespace Setting

variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

open PhysicalPlan Double
variable (I : Finset (Fin q)) (b d : Bit) (x : Fin k) (v : Fin k → ℂ)

theorem left_pair (U : CMatrix (Tape k q)) (Z : CMatrix (Fin k)) :
    attach C (S.campaign a) (leftTape C (S.campaign a) U) Z =
      S.pairOp C a 1 (U ⊗ₖ Z) := by
  ext u w
  simp only [attach,leftTape,pairOp,Iso.perm,Matrix.of_apply,Matrix.kroneckerMap_apply,
    splitPrice,Equiv.coe_fn_mk,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> first | simp_all only [one_mul,zero_mul,mul_one,mul_zero] <;> grind

theorem collect_site (s : Fin q) (i j : Fin k) :
    ∑ y, conj (v y) • S.markA C a b d s (x,y) (i,j) (columnUnit (i,j)) =
      fee K S.B • S.pairOp C a 1
        (atSite s (mark b d x v i j) ⊗ₖ Matrix.single i j (1:ℂ)) := by
  have hs (y : Fin k) : S.markA C a b d s (x,y) (i,j) (columnUnit (i,j)) =
      S.pairOp C a 1 (atSite s (aUnit K S.B b d (x,y) (i,j)) ⊗ₖ columnUnit (i,j)) :=
    S.left_pair C a _ _
  have hu : columnUnit (i,j) = Matrix.single i j (1:ℂ) := by
    ext
    simp [columnUnit,unitEntry,Matrix.single_apply]
  simp only [hs]
  simp only [hu,← pairOp_scale,← pairOp_sum_right]
  apply congrArg (S.pairOp C a 1)
  ext u w
  have hh := congrArg (fun A => A u.1 w.1) (site_collect K S.B b d x v i j s)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,
    Finset.sum_mul,mul_assoc] using congrArg (· * Matrix.single i j (1:ℂ) u.2 w.2) hh

theorem collect_sites (i j : Fin k) :
    ∑ y, conj (v y) • (∑ s ∈ I, S.markA C a b d s (x,y) (i,j) (columnUnit (i,j))) =
      fee K S.B • S.pairOp C a 1
        ((∑ s ∈ I, atSite s (mark b d x v i j)) ⊗ₖ Matrix.single i j (1:ℂ)) := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [collect_site,← Finset.smul_sum,← pairOp_sum_right]
  congr 2
  ext
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]

def totalRow (y : Fin k) := ∑ s ∈ I, S.rowA C a b d s (x,y)

theorem totalRow_eq (y : Fin k) :
    S.totalRow C a I b d x y =
      (k:ℂ)⁻¹ • ∑ i, ∑ j, ∑ s ∈ I, S.markA C a b d s (x,y) (i,j) (columnUnit (i,j)) := by
  unfold totalRow rowA
  rw [← Finset.smul_sum,Finset.sum_comm,Fintype.sum_prod_type]

theorem collect_row :
    ∑ y, conj (v y) • S.totalRow C a I b d x y =
      fee K S.B • S.pairOp C a 1 (cutMark I b d x v) := by
  simp only [totalRow_eq,smul_comm _ ((k:ℂ)⁻¹),← Finset.smul_sum]
  have rearrange (F : Fin k → Fin k → Fin k → CMatrix (S.Evidence C a)) :
      (∑ y, conj (v y) • (∑ i, ∑ j, F y i j)) = ∑ i, ∑ j, ∑ y, conj (v y) • F y i j := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [rearrange (fun y i j => ∑ s ∈ I, S.markA C a b d s (x,y) (i,j) (columnUnit (i,j)))]
  simp only [collect_sites,← Finset.smul_sum,← pairOp_sum_right]
  rw [smul_comm,cutMark,pairOp_scale]


end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
