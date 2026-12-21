import Accuracy.Optimal.Moderate.Extend

/-! # The second-stage record mark, summed over any set of candidate sites -/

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

def openEnd (J : Finset (Fin n)) (l q : Pair k) : Module.End ℂ (Flow M C) :=
  ∑ s ∈ J, T.edge s l q

theorem open_apply (J : Finset (Fin n)) (l q : Pair k) (F : Flow M C) :
    T.openEnd J l q F = ∑ s ∈ J, T.edge s l q F := LinearMap.sum_apply _ _ _

theorem open_local (J : Finset (Fin n)) (t : Fin n) (l q : Pair k) :
    Local t.val (T.openEnd (C := C) (prior J t) l q) :=
  Local.sum _ (fun s h => T.edge_local (s := s) (m := t.val) (mem_prior.mp h).2 _ _)

theorem open_cost (J : Finset (Fin n)) {d : Bit} (hF : T.risk d F 1) (l q : Pair k) :
    T.risk d (T.openEnd J l q F) (n^2 * 12) := by
  rw [open_apply]
  refine T.risk_sum (by norm_num) fun s _ => ?_
  exact (hF.mark (T.event 1) s l q).mono (by norm_num)

theorem source_edge (hF : T.Source F) (l q : Pair k) (s : Fin n) :
    T.pulse s (T.edge s l q F) :=
  mark_pulse T.hp (T.hb s) (T.tags s 1) (hF.early s) (fun t _ => hF.early t) l q

theorem edge_mass (hF : T.Source F) (s : Fin n) :
    ∑ l, ∑ q, T.score (T.edge s l q F) ≤ 4 * T.p * (k : ℝ)^2 := by
  refine (mark_bound T.hp (T.hb s) (T.tags s 1) (hF.early s)).trans ?_
  have hp := T.hp
  exact mul_le_of_le_one_right (by positivity) hF.mass

def openCost := n * (4 * T.p * (k : ℝ)^2)

theorem open_nonneg : 0 ≤ T.openCost := by
  have h := T.hp
  unfold openCost
  positivity

theorem open_mass (hF : T.Source F) (J : Finset (Fin n)) :
    ∑ l, ∑ q, T.score (T.openEnd J l q F) ≤ T.openCost := by
  have he (l q : Pair k) : T.score (T.openEnd J l q F) = ∑ s ∈ J, T.score (T.edge s l q F) := by
    rw [open_apply]
    exact T.score_sum _ (fun s _ => T.source_edge hF l q s)
  simp only [he]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Pair k))) (t := J)]
  have hp := T.hp
  exact sum_bound (by positivity) (fun s _ => T.edge_mass hF s)

theorem edge_row (h : ∀ q, T.earlier s (U q)) :
    ∑ l, T.score (∑ q, T.edge s l q (U q)) ≤ T.p * ∑ q, T.score (U q) :=
  mark_row T.hp (T.hb s) (T.tags s 1) h

theorem extend_open (hF : T.Source F) (ht : t ∉ J) (l q : Pair k) :
    T.score (T.head t (T.openEnd (prior J t) l q F)) ≤
      T.score (T.head t (T.openEnd J l q F)) := by
  rw [open_apply,open_apply]
  exact T.extend ht (fun s _ => T.source_edge hF l q s)

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
