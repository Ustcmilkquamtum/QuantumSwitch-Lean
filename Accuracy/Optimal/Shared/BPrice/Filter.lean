import Accuracy.Optimal.Shared.BPrice.Grid

/-! # Positive forms after contracting one index against a projection -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

variable {X : Type} [Fintype X]

def nonneg (L : Fin k → Fin k → CMatrix X) : Prop := ∀ v, 0 ≤ testLine L v

def product (Q : CMatrix (Fin k)) (L : Fin k → Fin k → CMatrix X)
    (p r : Pair k) := Q r.2 p.2 • L p.1 r.1

variable (Q : CMatrix (Fin k)) (L : Fin k → Fin k → CMatrix X)
    (f : Pair k → X → ℂ)

def column (t y : Fin k) := ∑ i, Q i t • f (y,i)

theorem product_square (hQ : IsStarProjection Q) :
    grid (product Q L) f = ∑ t, testLine L (column Q f t) := by
  have he : Q * Qᴴ = Q := by
    rw [show Qᴴ = Q from hQ.isSelfAdjoint,hQ.isIdempotentElem.eq]
  conv => lhs; rw [← he]
  simp only [grid,Fintype.sum_prod_type,product,Matrix.smul_mulVec,overlap_smul_right,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Finset.sum_mul,Complex.re_sum,testLine,column,Matrix.mulVec_sum,
    overlap_sum_left,Matrix.mulVec_smul]
  simp only [overlap_sum_right,overlap_smul_left,overlap_smul_right,Complex.re_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv => rhs; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv => rhs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun t _ => congrArg Complex.re (by ring)

theorem product_one :
    grid (product 1 L) f = ∑ i, testLine L (fun y => f (y,i)) := by
  rw [product_square _ _ _ (IsStarProjection.one _)]
  have h (t : Fin k) : column 1 f t = fun y => f (y,t) := by
    funext y
    simp [column,Matrix.one_apply,ite_smul]
  simp only [h]

theorem product_nonneg (hQ : IsStarProjection Q) (hL : nonneg L) :
    0 ≤ grid (product Q L) f := by
  rw [product_square _ _ _ hQ]
  exact Finset.sum_nonneg fun _ _ => hL _

theorem product_le (hQ : IsStarProjection Q) (hL : nonneg L) :
    grid (product Q L) f ≤ ∑ i, testLine L (fun y => f (y,i)) := by
  have h := product_nonneg _ L f hQ.one_sub hL
  have hd : grid (product (1-Q) L) f = grid (product 1 L) f - grid (product Q L) f := by
    simp only [grid,product,Matrix.sub_apply,sub_smul,Matrix.sub_mulVec,
      overlap_sub_right,Complex.sub_re,Finset.sum_sub_distrib]
  rw [hd,product_one] at h
  exact sub_nonneg.mp h

def reversed (L : Fin k → Fin k → CMatrix X) (p r : Pair k) :=
  if p.1 = r.1 then L p.2 r.2 else 0

theorem reversed_grid :
    grid (reversed L) f = ∑ y, testLine L (fun i => f (y,i)) := by
  simp only [grid,testLine,Fintype.sum_prod_type,reversed]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · simp
  intro z _ hz
  simp [Ne.symm hz]

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
