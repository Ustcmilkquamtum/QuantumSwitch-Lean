import Accuracy.Optimal.Moderate.OpenEnd

/-! # Closing a record at the last marked first-stage site -/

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

def close (t : Fin n) (U : Pair k → Flow M C) : Flow M C :=
  ∑ l, centered (half t) l (T.head t (U l))

theorem close_pulse (h : ∀ s : Fin n, t ≤ s → ∀ l, T.earlier s (U l)) :
    T.pulse t (T.close t U) := by
  refine Pulse.sum _ fun l _ => Pulse.tested T.hp (T.hb t) (T.tags t 0)
    (firstBell_watched (T.tags t 0) (h t le_rfl l)) ?_ l
  intro s hs
  exact (T.head_local (t := t) (m := s.val) hs).keeps le_rfl (h s hs.le l)

theorem close_score (h : ∀ l, T.earlier t (U l)) :
    T.score (T.close t U) ≤ (k : ℝ)⁻¹ * ∑ l, T.score (T.head t (U l)) := by
  unfold score magnitude close
  rw [Finset.sum_apply]
  exact fresh_column T.hp (T.hb t) t.isLt le_rfl
    (fun l => firstBell_watched (T.tags t 0) (h l))

theorem close_total (J : Finset (Fin n)) {V : Fin n → Pair k → Flow M C}
    (h : ∀ t ∈ J, ∀ s : Fin n, t ≤ s → ∀ l, T.earlier s (V t l)) :
    T.score (∑ t ∈ J, T.close t (V t)) ≤
      (k : ℝ)⁻¹ * ∑ t ∈ J, ∑ l, T.score (T.head t (V t l)) := by
  rw [T.score_sum J (fun t ht => T.close_pulse (h t ht)),Finset.mul_sum]
  exact Finset.sum_le_sum fun t ht => T.close_score (h t ht t le_rfl)

def bothEnds (A B : Finset (Fin n)) (q : Pair k) : Module.End ℂ (Flow M C) :=
  ∑ t ∈ A, ∑ l, centered (half t) l * T.head t * T.openEnd (prior B t) l q

theorem both_apply (A B : Finset (Fin n)) (q : Pair k) (F : Flow M C) :
    T.bothEnds A B q F =
      ∑ t ∈ A, T.close t (fun l => T.openEnd (prior B t) l q F) := by
  simp only [bothEnds,LinearMap.sum_apply,Module.End.mul_apply,close]

theorem both_local {A : Finset (Fin n)} (B : Finset (Fin n)) (q : Pair k)
    (h : ∀ t ∈ A, t < s) :
    Local s.val (T.bothEnds (C := C) A B q) := by
  refine Local.sum A fun t ht => Local.sum _ fun l _ => ?_
  have he : t.val < s.val := h t ht
  exact ((centered_local he l).mul (T.head_local he)).mul
    ((T.open_local B t l q).mono he.le)

theorem both_score (A B : Finset (Fin n)) (q : Pair k) (hF : T.Source F) :
    T.score (T.bothEnds A B q F) ≤
      (k : ℝ)⁻¹ * ∑ t ∈ A, ∑ l, T.score (T.head t (T.openEnd (prior B t) l q F)) := by
  rw [both_apply]
  refine T.close_total A ?_
  intro t _ s ht l
  exact (T.open_local B t l q).keeps ht (hF.early s)

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
