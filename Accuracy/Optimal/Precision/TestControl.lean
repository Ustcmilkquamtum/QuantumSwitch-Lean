import Accuracy.Optimal.Precision.PanelPositive

/-!
# Testing a bounded operator with a vector close to a subspace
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

open scoped MatrixOrder ComplexOrder

variable {X : Type} [Fintype X]

theorem testReal_mono {A B : CMatrix X} (h : A ≤ B) (v : X → ℂ) :
    testReal A v ≤ testReal B v := by
  have h1 : 0 ≤ testReal (B-A) v := ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v).1
  rw [testReal,Matrix.sub_mulVec,overlap_sub_right,Complex.sub_re] at h1
  exact sub_nonneg.mp h1

theorem testReal_id [DecidableEq X] (v : X → ℂ) : testReal 1 v = weight v := by
  rw [testReal,Matrix.one_mulVec,weight_real]

theorem testReal_sandwich (P A : CMatrix X) (v : X → ℂ) :
    testReal A (P *ᵥ v) = testReal (Pᴴ * A * P) v := by
  rw [testReal,testReal,overlap_apply,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

theorem testReal_neg (M : CMatrix X) (v : X → ℂ) :
    testReal M (-v) = testReal M v := by
  simp [testReal,overlap,Matrix.mulVec_neg]

theorem testReal_add {M : CMatrix X} (h : ∀ v, 0 ≤ testReal M v) (u v : X → ℂ) :
    testReal M (u+v) ≤ 2*(testReal M u + testReal M v) := by
  simpa only [testReal_neg,sub_neg_eq_add] using testReal_double h u (-v)

theorem testReal_cap [DecidableEq X] {A P Q : CMatrix X}
    {a d : ℝ} (hp : IsStarProjection P) (hc : Q*P = P) (hq : IsStarProjection Q)
    (h : Q * A * Q ≤ a • (1 : CMatrix X)) (ha : 0 ≤ a)
    (hn : ∀ x, 0 ≤ testReal A x) (hd : ∀ x, testReal A x ≤ d * weight x)
    (v : X → ℂ) :
    testReal A v ≤ 2 * (a * weight v + d * weight ((1-P) *ᵥ v)) := by
  have h1 : testReal A (P *ᵥ v) ≤ a * weight (P *ᵥ v) := by
    have he := testReal_mono h (P *ᵥ v)
    rw [show Q * A * Q = Qᴴ * A * Q from by rw [show Qᴴ = Q from hq.isSelfAdjoint],
      ← testReal_sandwich,Matrix.mulVec_mulVec,hc,testReal_scale,testReal_id] at he
    exact he
  have h2 := Bound.projection P hp.isSelfAdjoint hp.isIdempotentElem.eq v
  rw [one_mul] at h2
  have hs := testReal_add hn (P *ᵥ v) ((1-P) *ᵥ v)
  have he : P *ᵥ v + (1-P) *ᵥ v = v := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    abel
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add
    (h1.trans (mul_le_mul_of_nonneg_left h2 ha)) (hd _)) (by norm_num))

theorem line_as_real (L : Fin k → Fin k → CMatrix X) (v : Fin k → X → ℂ) :
    testLine L v = testReal (∑ y, ∑ z, columnUnit (y,z) ⊗ₖ L y z) (uncurry v) := by
  simp only [testLine,testReal_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [testReal]
  have he (i : Fin k) (x : X) :
      ((columnUnit (y,z) ⊗ₖ L y z) *ᵥ uncurry v) (i,x) =
        if y = i then (L y z *ᵥ v z) x else 0 := by
    rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
    simp [columnUnit,unitEntry,Matrix.mulVec,dotProduct,ite_mul,ite_and,Finset.sum_ite_irrel]
  congr 1
  rw [overlap,overlap,Fintype.sum_prod_type,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [he,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,uncurry_apply_pair]

end QuantumSwitch.Accuracy.Optimal.Precision
