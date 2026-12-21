import Accuracy.Optimal.Precision.CoreMotion

/-!
# The negative derivative before the inverse link

Its sum against the rotated metric is exactly the mixed pullback of
the active A derivative. No projection onto a subspace of the metric is
used in this cancellation.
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

namespace World
variable (l : Label K) (c d : Bit) (p : Pair k)

def kick : CMatrix (Code k K) :=
  Matrix.of fun u v => if l = T u.1 ∧ u.2.1 = 1 ∧ u.2.2 = (c,p.1) ∧
    v = (u.1,1,d,p.2) then 1 else 0

def dTwist (F : Frames k K) := -(kick l c d p * twist F.T)

theorem dTwist_entry (w : World k K) (u v : Code k K) :
    dTwist l c d p (frames w) u v =
      if l = T u.1 ∧ u.1 = v.1 ∧ u.2.1 = 1 ∧ v.2.1 = 1 ∧ (c,p.1) = u.2.2
      then -conj ((w l).val v.2.2 (d,p.2)) else 0 := by
  have he : (kick l c d p * twist (frames w).T) u v =
      if l = T u.1 ∧ u.2.1 = 1 ∧ u.2.2 = (c,p.1) then
        twist (frames w).T (u.1,1,d,p.2) v else 0 := by
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (u.1,1,d,p.2) (Finset.mem_univ _)]
    · simp [kick,ite_mul]
    · intro r _ hr
      simp [kick,hr]
  rw [dTwist,Matrix.neg_apply,he]
  by_cases h : l = T u.1
  · subst l
    simp [twist,controlled,frames,T]
    split_ifs <;> grind
  · simp [h]

theorem twist_motion [NeZero k] (u v : Code k K) :
    Motion l c d p (fun w => twist (frames w).T u v)
      (fun w => dTwist l c d p (frames w) u v)
      (fun w => dTwist l d c p.swap (frames w) u v) := by
  by_cases h : l = T u.1 ∧ u.1 = v.1 ∧ u.2.1 = 1 ∧ v.2.1 = 1
  · rcases h with ⟨rfl,ha,hu,hv⟩
    simp only [dTwist_entry,hu,hv,ha,eq_self,true_and,twist,controlled,
      Matrix.of_apply,ite_true]
    refine ((Motion.entry (T v.1) c d p v.2.2 u.2.2).conj).congr ?_ ?_
    all_goals
      intro w
      simp [apply_ite (starRingEnd ℂ)]
      split <;> simp
  · have hn (r : Data k) :
        ¬ (l = T u.1 ∧ u.1 = v.1 ∧ u.2.1 = 1 ∧ v.2.1 = 1 ∧ r = u.2.2) :=
      fun e => h ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩
    simp only [dTwist_entry,hn,ite_false]
    refine Motion.still _ _ _ _ (cont_twist _ _) ?_
    intro w V
    by_cases he : T u.1 = l
    · have ht : u.1 = v.1 ∧ u.2.1 = v.2.1 → u.2.1 = 0 := by
        rintro ⟨ha,hb⟩
        by_contra hh
        have hx (b : Bit) : b ≠ 0 → b = 1 := by fin_cases b <;> simp
        exact h ⟨he.symm,ha,hx _ hh,hb.symm.trans (hx _ hh)⟩
      by_cases hm : u.1 = v.1 ∧ u.2.1 = v.2.1
      · simp [twist,controlled,ht hm,hm.1,← hm.2]
      · simp [twist,controlled,hm]
    · unfold T at he
      simp only [twist,controlled,frames,Matrix.of_apply,update_of_ne he]

theorem weighted_kick (M : Tag K → CMatrix (Fin k)) :
    (∑ a, ∑ r : Pair k, M a r.1 r.2 • kick (T a) c d r) = boost 1 c d M := by
  ext ⟨a,b,i,x⟩ ⟨e,g,j,y⟩
  simp [Matrix.sum_apply,kick,T,boost,atGroup,Fintype.sum_prod_type,
    ite_and,mul_ite,Finset.sum_ite_irrel]
  split_ifs <;> grind

end World

end QuantumSwitch.Accuracy.Optimal.Precision
