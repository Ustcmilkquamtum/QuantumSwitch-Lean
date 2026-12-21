import Accuracy.Optimal.Moderate.Closing

/-! # Squared column norm of the two record marks on any fixed prefix -/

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

variable {J A₀ B₀ : Finset (Fin n)}

def aggregate (x a : ℝ) := 2 * (T.scale 0 * x + n * (Real.exp (-(k : ℝ)) * a))

theorem aggregate_mono {x y : ℝ} (h : x ≤ y) (a : ℝ) :
    T.aggregate x a ≤ T.aggregate y a :=
  mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h (T.scale_nonneg _)) le_rfl) (by norm_num)

theorem aggregate_pos {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) : 0 ≤ T.aggregate x a := by
  have he := T.scale_nonneg 0
  unfold aggregate
  positivity

theorem aggregate_sum {L : Type} (J : Finset L) (f : L → ℝ) (a : ℝ) :
    ∑ i ∈ J, T.aggregate (f i) a = T.aggregate (∑ i ∈ J, f i) (J.card * a) := by
  simp only [aggregate,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]

theorem aggregate_pairs (f : Pair k → ℝ) (a : ℝ) :
    ∑ i, T.aggregate (f i) a = T.aggregate (∑ i, f i) ((k : ℝ)^2 * a) := by
  rw [T.aggregate_sum,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq]

theorem all_first (J : Finset (Fin n)) {a : ℝ} (hU : ∀ q, T.risk 0 (U q) a) :
    ∑ t ∈ J, ∑ q, T.score (T.head t (U q)) ≤
      T.aggregate (∑ q, T.score (U q)) (k^2 * a) := by
  rw [Finset.sum_comm,← T.aggregate_pairs (fun q => T.score (U q))]
  exact Finset.sum_le_sum fun q _ => T.first_total J (hU q)

def columnCost :=
  (k : ℝ)⁻¹ * T.aggregate T.openCost (k^2 * (k^2 * (n^2 * 12)))

theorem column_pos : 0 ≤ T.columnCost :=
  mul_nonneg (by positivity) (T.aggregate_pos T.open_nonneg (by positivity))

theorem column {A B : Finset (Fin n)} (hAB : Disjoint A B) (hF : T.Source F) :
    ∑ q, T.score (T.bothEnds A B q F) ≤ T.columnCost := by
  refine (Finset.sum_le_sum fun q _ => T.both_score A B q hF).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg k))
  refine le_trans (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun t ht =>
    Finset.sum_le_sum fun l _ => T.extend_open hF (Finset.disjoint_left.mp hAB ht) l q) ?_
  have h (q : Pair k) := T.all_first A (U := fun l => T.openEnd B l q F)
    (fun l => T.open_cost B (hF.cost 0) l q)
  refine (Finset.sum_le_sum fun q _ => h q).trans ?_
  rw [T.aggregate_pairs,Finset.sum_comm]
  exact T.aggregate_mono (T.open_mass hF B) _

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
