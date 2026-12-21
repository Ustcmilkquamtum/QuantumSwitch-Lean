import Accuracy.Optimal.Precision.Program.Gain
import Accuracy.Optimal.Precision.Transfer

/-! # Raw non-star transfer for a single group -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

def debit (g : Bit) (w : Fin k → ℂ) : CMatrix (Record k) :=
  (1/12:ℂ) • move g g (ray w ⊗ₖ (1 : CMatrix (Fin k)))

theorem altered (F : Frames k K) (U : CMatrix (Data k)) (D : CMatrix (Record k)) :
    pull (freshCore F U) (alter D (freshCore F U)) = pull (coreB F) (alter D (coreB F)) := by
  rw [pull,pull,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [alter,freshCore,Sum.elim_inl,Sum.elim_inr,Matrix.mul_zero]

theorem dark_pull (F : Frames k K) (D : CMatrix (Record k)) (u v : Code k K) :
    pull (coreB F) (alter D (coreB F)) u v =
      conj (coeff u.2.1) * coeff v.2.1 *
        ((k:ℂ)⁻¹ * ∑ i, ∑ j, overlap (screen F.T F.VB 2 u i) (screen F.T F.VB 2 v j) *
          overlap (payloadB k K u i) (after D (payloadB k K) v j)) := by
  rw [← emission_pair,pull,Fintype.sum_sum_type]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    show ∀ z : ℂ, star z = conj z from fun _ => rfl,alter_B]
  simp only [coreB,alter,Sum.elim_inl,Sum.elim_inr,darkB,Matrix.of_apply,
    Matrix.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,map_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dark_local (F : Frames k K) (D : CMatrix (Record k)) (a b : Tag K)
    (r s i j : Bit) (x y : Fin k) :
    pull (coreB F) (alter D (coreB F)) (a,r,i,x) (b,s,j,y) =
      if a = b ∧ r = s ∧ i = j then
        conj (coeff r) * coeff s * ((k:ℂ)⁻¹ * ∑ t, D (i,xy r x t) (j,xy s y t))
      else 0 := by
  rw [dark_pull]
  simp only [screen_pair F.T F.VB 2 (by decide)]
  by_cases ha : a = b
  · by_cases hr : r = s
    · by_cases hi : i = j
      · simp [ha,hr,hi,ite_mul,payloadB,after,ket,overlap,mulVec,dotProduct,ite_mul,mul_ite]
      · simp [hi]
    · simp [hr]
  · simp [ha]

theorem sum_ray_one (hw : lengthSq w = 1) : ∑ t, ray w t t = 1 := by
  change (ray w).trace = 1
  rw [ray,Matrix.trace_vecMulVec,dotProduct_comm,← lengthSq_inner,hw,Complex.ofReal_one]


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
