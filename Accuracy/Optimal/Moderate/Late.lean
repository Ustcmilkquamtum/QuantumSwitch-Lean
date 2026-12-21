import Accuracy.Optimal.Moderate.Column

/-! # The derivative follows both record marks -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Trial

variable [NeZero k] (T : Trial M)
open Flow

variable {F G : Flow M C} {U : Pair k → Flow M C}

variable {J X Y : Finset (Fin n)} {V : Fin n → Pair k → Flow M C}

def late (X Y : Finset (Fin n)) (V : Fin n → Pair k → Flow M C) : Flow M C :=
  ∑ r ∈ Y, ∑ q, T.bothEnds (prior X r) Y q (V r q)

def lateCost := n * (T.p / k * T.columnCost)

theorem late_pos : 0 ≤ T.lateCost :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (div_nonneg T.hp (Nat.cast_nonneg _)) T.column_pos)

theorem late_pulse (X Y : Finset (Fin n)) (hU : T.Change s F U) :
    T.pulse s (∑ q, T.bothEnds (prior X s) Y q (U q)) := by
  refine Pulse.sum _ (fun q _ => hU.test_pulse (L := fun q => T.bothEnds (prior X s) Y q) ?_ q)
  exact fun q => T.both_local _ _ (fun _ h => (mem_prior.mp h).2)

theorem late_score (hXY : Disjoint X Y) (hF : T.Source F)
    (h : ∀ s ∈ Y, T.Change s F (V s)) :
    T.score (T.late X Y V) ≤ T.lateCost := by
  have hc := mul_nonneg (div_nonneg T.hp (Nat.cast_nonneg k)) T.column_pos
  refine T.score_cap hc (fun s hs => T.late_pulse _ _ (h _ hs)) ?_
  intro s hs
  refine ((h _ hs).test_row (L := fun q => T.bothEnds (prior X s) Y q)
    (fun q => T.both_local _ _ (fun _ h => (mem_prior.mp h).2))).trans ?_
  exact mul_le_mul_of_nonneg_left (T.column (hXY.mono_left (Finset.filter_subset _ _)) hF)
    (div_nonneg T.hp (Nat.cast_nonneg _))

theorem late_zero (X : Finset (Fin n)) (hG : T.Source G)
    (h : ∀ s ∈ Y, T.Change s F (V s)) :
    overlap (G (T.final C)) (T.late X Y V (T.final C)) = 0 := by
  rw [late,Finset.sum_apply,overlap_sum_right]
  exact Finset.sum_eq_zero fun s hs => (T.late_pulse X Y (h _ hs)).vanishes (hG.early s)

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
