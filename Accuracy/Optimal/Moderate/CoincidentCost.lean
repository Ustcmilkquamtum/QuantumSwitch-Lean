import Accuracy.Optimal.Moderate.Coincident

/-! # The insertion row at coincident positions, followed by the first Bell-sum estimate -/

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

def jointHeadRisk (k : ℕ) := (k : ℝ)^4 * (4 * jointRisk k)

def packedLoss (k n : ℕ) := (k : ℝ)^2 * (n * (Real.exp (-(k : ℝ)) *
  (n^2 * (k^2 * (2 * jointHeadRisk k)))))

theorem packed_score (t : Fin n) (h : ∀ s ∈ Y, T.Change s F (V s)) :
    ∑ l, T.score (T.head t (∑ s ∈ prior Y t, T.coincident V s l)) ≤
      2 * (T.scale 1 * ∑ s ∈ prior Y t, ∑ l, T.score (T.head t (T.coincident V s l)) +
        packedLoss k n) := by
  simp only [map_sum]
  refine pack_insertion (E := T.final C) (e := T.event 1) (R := T.height 1)
    (U := fun s l => T.head t (T.coincident V s l)) (prior Y t) ?_ (T.height_ge 1)
    (a := jointHeadRisk k) (by unfold jointHeadRisk jointRisk; positivity) ?_
  · intro s hs z
    have he : s ≠ t := (mem_prior.mp hs).2.ne
    exact fixed_mark (T.event 0) (T.event 1) he z (V s)
  · intro s hs l
    exact (T.jointRisk_bound (h s (mem_prior.mp hs).1) 1 l).firstBell (T.event 0) t

def coincidentBound := 2 * (T.scale 1 * (n * T.jointFirst) + n * packedLoss k n)

theorem coincident_score (X : Finset (Fin n)) (hF : T.Source F)
    (h : ∀ s ∈ Y, T.Change s F (V s)) :
    ∑ t ∈ X, ∑ l, T.score (T.head t (∑ s ∈ prior Y t, T.coincident V s l)) ≤
      T.coincidentBound := by
  refine (Finset.sum_le_sum fun t _ =>
    T.packed_score t h).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (T.jointFirst_score X hF h) (T.scale_nonneg _)) ?_) (by norm_num)
  exact sum_bound (by unfold packedLoss jointHeadRisk jointRisk; positivity) (fun _ _ => le_rfl)

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
