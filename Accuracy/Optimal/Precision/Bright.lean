import Accuracy.Optimal.Precision.ActiveChange

/-!
# The two visible B derivatives on the active code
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

def columnUnit (p : Pair k) := unitEntry p

theorem axis_bell_pair (F : Frames k K) (a b : Tag K) (i j : Bit) (x y : Fin k) :
    (∑ r : Port k K, conj (bell 2 * axis a 3 F.U i x r) * (bell 2 * axis b 3 F.U j y r)) =
      (2:ℂ)⁻¹ * (if a = b ∧ i = j ∧ x = y then 1 else 0) := by
  have he : overlap (axis a 3 F.U i x) (axis b 3 F.U j y) =
      if a = b ∧ i = j ∧ x = y then 1 else 0 := by simp [axis_pair,column_pair,ite_and]
  rw [← he,overlap,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul,conj_bell,show (2:ℂ)⁻¹ = bell 2 * bell 2 by simpa using (bell_sq 2).symm]
  ring

theorem rise_pull (F : Frames k K) (c d : Bit) (p : Pair k) :
    pull (coreB F) (rise F c d p) =
      ((2:ℂ)⁻¹) • boost 1 c d (fun _ => columnUnit p) := by
  ext ⟨a,s,i,x⟩ ⟨b,t,j,y⟩
  rw [pull,Fintype.sum_sum_type]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,coreB,rise,Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply,mul_zero,
    Finset.sum_const_zero,zero_add,Fintype.sum_unique,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul]
  by_cases ht : t = 1 ∧ (j,y) = (d,p.2)
  · rcases ht with ⟨rfl,ht⟩
    cases Prod.mk.inj ht with
    | intro hj hy =>
      subst j; subst y
      fin_cases s
      · simp [bright,boost]
      · simpa [bright,boost,atGroup,columnUnit,unitEntry,ite_and,Prod.ext_iff,eq_comm (a := x)]
          using axis_bell_pair F a b i c x p.1
  · simp only [ite_eq_right ht,mul_zero,Finset.sum_const_zero]
    simp [boost,atGroup,columnUnit,unitEntry]
    grind

theorem flashB_zero (F : Frames k K) (a : Tag K → Prop) [DecidablePred a]
    (b c d : Bit) (p : Pair k) (h : c ≠ d) :
    pull (coreB F) (flashB F (payloadB k K) a b c d p) = 0 := by
  ext u v
  rw [flashB_pull]
  by_cases hz : focus a b d v ∧ u.1 = v.1 ∧ u.2.1 = b ∧ atGroup u = c
  · have hn : u.2.2.1 ≠ v.2.2.1 := by
      exact fun he => h (hz.2.2.2.symm.trans (he.trans hz.1.2.2.symm))
    simp [hz,payloadB,hn]
  · simp [hz]

end QuantumSwitch.Accuracy.Optimal.Precision
