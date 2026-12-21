import Accuracy.Optimal.Moderate.Early

/-! # The causal test in the original physical order -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

theorem split_order {Z : Type*} [AddCommMonoid Z] {X Y : Finset (Fin n)}
    (h : Disjoint X Y) (f : Fin n → Fin n → Z) :
    ∑ t ∈ X, ∑ r ∈ Y, f t r =
      (∑ r ∈ Y, ∑ t ∈ prior X r, f t r) + ∑ t ∈ X, ∑ r ∈ prior Y t, f t r := by
  simp only [prior,Finset.sum_filter]
  conv => rhs; arg 1; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun r hr => ?_
  have he : t ≠ r := fun e => Finset.disjoint_left.mp h ht (e.symm ▸ hr)
  rcases lt_or_gt_of_ne he with h|h <;> simp [h,not_lt.mpr h.le]

namespace Trial

variable [NeZero k] (T : Trial M)
open Flow

variable {F G : Flow M C} {X Y : Finset (Fin n)} {V : Fin n → Pair k → Flow M C}

def testD (X Y : Finset (Fin n)) (V : Fin n → Pair k → Flow M C) :=
  ∑ q, T.bothEnds X Y q (∑ r ∈ Y, V r q)

theorem close_sum {L : Type} (J : Finset L) (t : Fin n) (Z : L → Pair k → Flow M C) :
    T.close t (fun l => ∑ i ∈ J, Z i l) = ∑ i ∈ J, T.close t (Z i) := by
  simp only [close,map_sum]
  rw [Finset.sum_comm]

theorem testD_split (hXY : Disjoint X Y) (V : Fin n → Pair k → Flow M C) :
    T.testD X Y V = T.late X Y V + T.early X Y V := by
  let f (t r : Fin n) (q : Pair k) :=
    T.close t (fun l => T.openEnd (prior Y t) l q (V r q))
  have he (q : Pair k) :
      T.bothEnds X Y q (∑ r ∈ Y, V r q) =
        (∑ r ∈ Y, T.bothEnds (prior X r) Y q (V r q)) +
          ∑ t ∈ X, ∑ r ∈ prior Y t, f t r q := by
    simp only [both_apply,map_sum]
    rw [Finset.sum_comm]
    exact split_order hXY (fun t r => f t r q)
  have hj (t : Fin n) :
      T.close t (T.entries (prior Y t) V) = ∑ q, ∑ r ∈ prior Y t, f t r q := by
    unfold entries
    rw [T.close_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [map_sum]
    exact T.close_sum (prior Y t) t (fun r l => T.openEnd (prior Y t) l q (V r q))
  simp only [testD,he,Finset.sum_add_distrib,late,early,hj]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

def timingCost := 2 * (T.lateCost + T.earlyCost)

theorem timing (hXY : Disjoint X Y) (hF : T.Source F) (hG : T.Source G)
    (h : ∀ s ∈ Y, T.Change s F (V s)) :
    overlap (G (T.final C)) (T.testD X Y V (T.final C)) = 0 ∧
      T.score (T.testD X Y V) ≤ T.timingCost := by
  rw [T.testD_split hXY]
  constructor
  · rw [Pi.add_apply,overlap_add_right,T.late_zero X hG h,T.early_zero X hG h,add_zero]
  · exact (T.score_add _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (T.late_score hXY hF h) (T.early_score hXY hF h)) (by norm_num))

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
