import Accuracy.Optimal.Precision.BLocal

/-! # Unnormalised one-site pullback on both input stages -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.BPrice
open Lower Lower.Frame Moments Precision

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}

variable (F : Frames k K) (e : Bit) (X Y : CMatrix (Fin k))

theorem crossed (D : CMatrix (Record k)) (u v : Code k K) :
    pull (coreB F) (alter D (coreB F)) u v =
      conj (coeff u.2.1) * coeff v.2.1 *
        ((k:ℂ)⁻¹ * ∑ i, ∑ j, overlap (screen F.T F.VB 2 u i) (screen F.T F.VB 2 v j) *
          overlap (payloadB k K u i) (after D (payloadB k K) v j)) := by
  rw [← emission_pair,pull,Fintype.sum_sum_type]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,alter_B]
  simp only [coreB,Precision.alter,Sum.elim_inl,Sum.elim_inr,darkB,Matrix.of_apply,
    Matrix.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,map_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem payload (D : CMatrix (Record k)) (u v : Code k K) (i j : Fin k) :
    overlap (payloadB k K u i) (after D (payloadB k K) v j) =
      D (u.2.2.1,xy u.2.1 u.2.2.2 i) (v.2.2.1,xy v.2.1 v.2.2.2 j) := by
  simp [payloadB,after,overlap,ket,Matrix.mulVec,dotProduct]

theorem unfiltered :
    pull (coreB F) (alter (move e e (X ⊗ₖ Y)) (coreB F)) =
      ((k:ℂ)⁻¹ * X.trace) • Precision.boost 0 e e (fun _ => Y) +
      ((2:ℂ)⁻¹ * (k:ℂ)⁻¹ * Y.trace) • Precision.boost 1 e e (fun _ => X) := by
  ext ⟨a,s,c,x⟩ ⟨b,t,d,y⟩
  rw [crossed]
  simp only [screen_pair _ _ _ (by decide : (2:Fin 4) ≠ 1),payload,move,Matrix.of_apply,
    Matrix.kroneckerMap_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,World.boost_fixed]
  by_cases hm : a = b ∧ s = t ∧ c = e ∧ d = e
  · obtain ⟨ha,hs,hc,hd⟩ := hm
    subst b; subst t; subst c; subst d
    fin_cases s
    · simp [xy,coeff,ite_mul,Matrix.trace]
      rw [mul_assoc,Finset.sum_mul]
    · simp [xy,coeff,ite_mul,Matrix.trace,Finset.mul_sum,conj_bell,bell_sq]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hg (r : Bit) : ¬ (a = b ∧ s = r ∧ t = r ∧ c = e ∧ d = e) := by grind
  simp only [ite_eq_right (hg 0),ite_eq_right (hg 1),mul_zero,zero_add]
  by_cases he : c = e ∧ d = e
  · have hz (i j : Fin k) : ¬ (a = b ∧ s = t ∧ c = d ∧ i = j) := by grind
    simp only [ite_eq_right (hz _ _),zero_mul,Finset.sum_const_zero,mul_zero]
  simp only [ite_eq_right he,mul_zero,Finset.sum_const_zero]

end QuantumSwitch.Accuracy.Optimal.Shared.BPrice
