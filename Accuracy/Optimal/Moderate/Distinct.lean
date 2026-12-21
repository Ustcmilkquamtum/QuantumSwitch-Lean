import Accuracy.Optimal.Moderate.TimeSplit
import Accuracy.Optimal.Moderate.Late

/-! # Distinct second-stage positions, classified by the last change -/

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

theorem change_pulse (J : Finset (Fin n)) (h : T.Change s F (V s)) (l : Pair k) :
    T.pulse s (T.changeLast J V s l) := by
  exact Pulse.sum _ fun q _ => h.test_pulse (L := fun q => T.openEnd (prior J s) l q)
    (fun q => T.open_local J s l q) q

theorem change_total (J : Finset (Fin n)) (hF : T.Source F) (h : T.Change s F (V s)) :
    ∑ l, T.score (T.changeLast J V s l) ≤ T.p / k * T.openCost := by
  have he (l : Pair k) := h.test_row (L := fun q => T.openEnd (prior J s) l q)
    (fun q => T.open_local J s l q)
  refine (Finset.sum_le_sum fun l _ => he l).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (T.open_mass hF _)
    (div_nonneg T.hp (Nat.cast_nonneg _))

theorem derivative_earlier (h : ∀ s ∈ J, T.Change s F (V s)) (ht : s ≤ t) (q : Pair k) :
    T.earlier t (∑ r ∈ prior J s, V r q) := by
  refine T.sum_cut _ fun r hr => ?_
  exact (h r (mem_prior.mp hr).1).early t ((mem_prior.mp hr).2.trans_le ht) q

theorem mark_pulse (h : ∀ s ∈ J, T.Change s F (V s)) (s : Fin n) (l : Pair k) :
    T.pulse s (T.markLast J V s l) := by
  exact Pulse.sum _ fun q _ => Flow.mark_pulse T.hp (T.hb s) (T.tags s 1)
    (T.derivative_earlier h le_rfl q) (fun t ht => T.derivative_earlier h ht.le q) l q

theorem derivative_mass (hF : T.Source F) (h : ∀ s ∈ J, T.Change s F (V s)) :
    ∑ q, T.score (∑ r ∈ J, V r q) ≤ n * (T.p * k) := by
  have he (q : Pair k) : T.score (∑ r ∈ J, V r q) = ∑ r ∈ J, T.score (V r q) :=
    T.score_sum _ (fun r hr => (h r hr).pulse q)
  simp only [he]
  rw [Finset.sum_comm]
  exact sum_bound (mul_nonneg T.hp (by positivity)) fun r hr => (h r hr).mass hF

theorem mark_total (hF : T.Source F) (h : ∀ s ∈ J, T.Change s F (V s)) (s : Fin n) :
    ∑ l, T.score (T.markLast J V s l) ≤ T.p * (n * (T.p * k)) := by
  refine (T.edge_row (U := fun q => ∑ r ∈ prior J s, V r q)
    (T.derivative_earlier h le_rfl)).trans ?_
  apply mul_le_mul_of_nonneg_left _ T.hp
  exact T.derivative_mass hF fun r hr => h r (mem_prior.mp hr).1

def distinctCost (k n : ℕ) := (k : ℝ)^4 * (n^2 * 12)

theorem change_risk (J : Finset (Fin n)) (h : T.Change s F (V s)) (l : Pair k) :
    T.risk 0 (T.changeLast J V s l) (distinctCost k n) :=
  T.risk_pairs (by positivity) fun q => T.open_cost _ (h.cost q 0) l q

theorem mark_risk (h : ∀ s ∈ J, T.Change s F (V s)) (s : Fin n) (l : Pair k) :
    T.risk 0 (T.markLast J V s l) (distinctCost k n) := by
  refine T.risk_pairs (by positivity) ?_
  intro q
  have hc := T.risk_sum (J := prior J s) (U := fun r => V r q)
    (by norm_num : (0:ℝ) ≤ 1) (fun r hr => (h r (mem_prior.mp hr).1).cost q 0)
  exact (hc.mark (T.event 1) s l q).mono (by ring_nf; exact le_rfl)

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
