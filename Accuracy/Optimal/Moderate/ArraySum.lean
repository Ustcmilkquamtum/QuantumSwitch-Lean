import Accuracy.Optimal.Moderate.ProjectionScore

/-! # Summing the two-endpoint comparison over arbitrary position pairs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable [Fintype G]

def pairPortion (F : Fin n → Fin n → Prop) [DecidableRel F]
    (I J : Finset (Fin n)) (u : Wave n (Fin k) G) :=
  ∑ s, ∑ t, if F t s ∧ t ∈ I ∧ s ∈ J then weight (triple t s u) else 0

theorem pairPortion_subscore (F : Fin n → Fin n → Prop) [DecidableRel F]
    (I J : Finset (Fin n)) (u : Wave n (Fin k) G) :
    pairPortion F I J u = subscore I J F u := by
  have he (s : Fin n) : (∑ t, if F t s ∧ t ∈ I ∧ s ∈ J then weight (triple t s u) else 0) =
      if s ∈ J then ∑ t ∈ I with F t s, weight (triple t s u) else 0 := by
    by_cases hs : s ∈ J
    · rw [ite_eq_left hs,← Finset.sum_filter]
      congr 1
      ext t
      simp [hs,and_comm]
    · simp [hs]
  simp only [pairPortion,he,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,subscore]

theorem pairPortion_bound (F : Fin n → Fin n → Prop) [DecidableRel F]
    (I J : Finset (Fin n)) (u : Wave n (Fin k) G) :
    pairPortion F I J u ≤ rectangle I J u :=
  (pairPortion_subscore F I J u).le.trans (subscore_le I J F u)

theorem pairPortion_split (F : Fin n → Fin n → Prop) [DecidableRel F]
    (I J U V : Finset (Fin n)) (u : Wave n (Fin k) G) :
    pairPortion F (I ∪ U) (J ∪ V) u ≤
      pairPortion F I J u + rectangle U (J ∪ V) u + rectangle (I ∪ U) V u := by
  refine le_trans ?_ (add_le_add
    (add_le_add le_rfl (pairPortion_bound F U (J ∪ V) u)) (pairPortion_bound F (I ∪ U) V u))
  simp only [pairPortion,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  have hw := weight_nonneg (triple t s u)
  simp only [Finset.mem_union]
  split_ifs <;> first | linarith only [hw] | tauto

namespace Ensemble

variable {M : Machine k n} {C : Protocol k n} [NeZero k]

def array (M : Machine k n) (D : Fin n → Geometry k)
    (F : Fin n → Fin n → Prop) [DecidableRel F] (v : State C) :=
  ∑ s, ∑ t, if F t s then rawScore M D t s v else 0

def portion (E : Ensemble M C) (pick : M.Pick)
    (F : Fin n → Fin n → Prop) [DecidableRel F] (v : State C) :=
  ∑ i, pairPortion F (E.selected (pick 0) i) (E.selected (pick 1) i) (E.assembled i v)

omit [NeZero k] in
theorem portion_eq (E : Ensemble M C) (pick : M.Pick)
    (F : Fin n → Fin n → Prop) [DecidableRel F] (v : State C) :
    E.portion pick F v = ∑ s, ∑ t, if F t s then E.pairScore pick t s v else 0 := by
  rw [portion]
  simp only [pairPortion]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : F t s <;> simp [h,pairScore]

omit [NeZero k] in
theorem portion_le (E : Ensemble M C) (pick : M.Pick)
    (F : Fin n → Fin n → Prop) [DecidableRel F] (v : State C) :
    E.portion pick F v ≤ E.score (E.selected (pick 0)) (E.selected (pick 1)) v :=
  Finset.sum_le_sum fun _ _ => pairPortion_bound _ _ _ _

theorem compare_array {pick : M.Pick} (hp : M.Tests pick)
    (D : Fin n → Geometry k) (F : Fin n → Fin n → Prop) [DecidableRel F]
    (hF : ∀ t s, F t s → t ≠ s) (v : State C) :
    array M D F v ≤ 16 * (run M C D n).portion pick F v := by
  rw [portion_eq,array]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => by
    by_cases h : F t s
    · rw [ite_eq_left h,ite_eq_left h]
      exact compare_pair hp D (hF t s h) v
    · simp [h]

end Ensemble


end QuantumSwitch.Accuracy.Optimal.Moderate
