import Accuracy.Optimal.Moderate.Distinct

/-!
# The two second-stage operations at the same site

The centered row costs at most four times the single-coordinate
dimension. The uncoupled matrix-unit column contributes one more
factor of the dimension, with no loss from postselection.
-/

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

def jointCost := (k : ℝ) * (4*k*(T.p*k))

def jointRisk (k : ℕ) := (k : ℝ)^4 * 12

omit [NeZero k] in
theorem jointRisk_pos (k : ℕ) : 0 ≤ jointRisk k := by unfold jointRisk; positivity

theorem jointScore (hF : T.Source F) (h : T.Change s F (V s)) :
    ∑ l, T.score (T.coincident V s l) ≤ T.jointCost := by
  let E := T.final C
  let G (q : Pair k) := gate (T.event 1) s (V s q)
  let H := ∑ q, centered (half s) q (G q)
  have he (l : Pair k) : T.coincident V s l = unit (stored s) l H := by
    simp only [coincident,edge,H,G,map_sum,mark_swap]
  simp only [he,score,magnitude]
  rw [unit_total]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hh : weight (H E) ≤ 4 * k * ∑ q, weight (G q E) := by
    rw [show H E = ∑ q, centered (half s) q (G q) E by simp only [H,Finset.sum_apply]]
    exact centered_row E (half s) G
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Finset.sum_le_sum fun q _ => gate_weight E (T.event 1) s (V s q)).trans (h.mass hF)

theorem jointRisk_bound (h : T.Change s F (V s)) (d : Bit) (l : Pair k) :
    T.risk d (T.coincident V s l) (jointRisk k) :=
  T.risk_pairs (by norm_num) (fun q =>
    ((h.cost q d).mark (T.event 1) s l q).mono (by norm_num))

def jointFirst := T.aggregate T.jointCost (k^2 * jointRisk k)

theorem jointFirst_pos : 0 ≤ T.jointFirst := by
  have hp := T.hp
  exact T.aggregate_pos (by unfold jointCost; positivity)
    (mul_nonneg (by positivity) (jointRisk_pos _))

theorem jointFirst_score (X : Finset (Fin n)) (hF : T.Source F)
    (h : ∀ s ∈ Y, T.Change s F (V s)) :
    ∑ t ∈ X, ∑ s ∈ prior Y t, ∑ l, T.score (T.head t (T.coincident V s l)) ≤ n * T.jointFirst := by
  refine le_trans (Finset.sum_le_sum fun t _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (show prior Y t ⊆ Y from Finset.filter_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => T.score_nonneg _)) ?_
  rw [Finset.sum_comm]
  refine sum_bound T.jointFirst_pos fun s hs => ?_
  exact (T.all_first X (U := T.coincident V s) (T.jointRisk_bound (h s hs) 0)).trans
    (T.aggregate_mono (T.jointScore hF (h s hs)) _)

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
