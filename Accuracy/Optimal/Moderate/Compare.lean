import Accuracy.Optimal.Moderate.Payments

/-!
# Comparison with the scored pairs of actual tests

The argument keeps the filter indices for the two distinguished sites
fixed throughout the scan, and sums all other outcomes by completeness.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {n k : ℕ} {G H R : Type} {s t i : Fin n}

variable {A B : Type} {C : Protocol k n}

namespace Ensemble

variable {M : Machine k n} {pick : M.Pick} [NeZero k]

def partialScore (E : Ensemble M C) (pick : M.Pick) (D : Fin n → Geometry k)
    (m : ℕ) (t s : Fin n) (v : State C) :=
  ∑ i, if covered m t s (E.selected (pick 0) i) (E.selected (pick 1) i) then
    Machine.charged D m t s (E.vector i v) else 0

def pairScore (E : Ensemble M C) (pick : M.Pick) (t s : Fin n) (v : State C) :=
  ∑ i, if t ∈ E.selected (pick 0) i ∧ s ∈ E.selected (pick 1) i then
    weight (triple t s (E.assembled i v)) else 0

def rawScore (M : Machine k n) (D : Fin n → Geometry k) (t s : Fin n) (v : State C) :=
  Machine.charged D 0 t s ((seed M C).vector () v)

theorem partial_seed (pick : M.Pick) (D : Fin n → Geometry k) (t s : Fin n) (v : State C) :
    (seed M C).partialScore pick D 0 t s v = rawScore M D t s v := by
  simp [partialScore,seed,covered,rawScore]

theorem partial_end (E : Ensemble M C) (pick : M.Pick) (D : Fin n → Geometry k)
    (t s : Fin n) (v : State C) :
    E.partialScore pick D n t s v = E.pairScore pick t s v := by
  simp only [partialScore,pairScore,covered,t.isLt,s.isLt,true_implies,Machine.charged,
    prepare_end,three_weight,assembled,wire]

theorem partial_step {E : Ensemble M C} (hp : M.Tests pick) (hr : E.Ready)
    (D : Fin n → Geometry k) (h : t ≠ s) (v : State C)
    (hu : ∀ j, Vacant i (E.vector j v)) :
    E.partialScore pick D i.val t s v ≤
      multiplier i t s * (E.advance i (D i)).partialScore pick D (i.val+1) t s v := by
  rw [partialScore,partialScore,advance_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => Machine.charged_step D hp h _ _ (hu j) (hr j i v)

theorem payment_le (hp : M.Tests pick) (D : Fin n → Geometry k) (h : t ≠ s) (v : State C)
    {m : ℕ} (hm : m ≤ n) :
    rawScore M D t s v ≤ payment m t s * (run M C D m).partialScore pick D m t s v := by
  induction m with
  | zero => simp [run_zero,partial_seed,payment]
  | succ m ih =>
    let i : Fin n := ⟨m,hm⟩
    refine (ih (Nat.le_of_succ_le hm)).trans ?_
    have he : payment (m+1) t s = payment m t s * multiplier i t s := payment_next i h
    rw [he,mul_assoc,run_succ M C D hm]
    refine mul_le_mul_of_nonneg_left ?_ (payment_nonneg _ _ _)
    exact partial_step hp (scan_ready M C D (chronology n m)) D h v
      (i := i) (fun j => scan_vacant M C D _ (by rw [mem_chronology]; exact Nat.lt_irrefl m) j v)

theorem compare_pair (hp : M.Tests pick) (D : Fin n → Geometry k) (h : t ≠ s) (v : State C) :
    rawScore M D t s v ≤ 16 * (run M C D n).pairScore pick t s v := by
  have he := payment_le hp D h v (le_refl n)
  rw [payment,ite_eq_left t.isLt,ite_eq_left s.isLt,partial_end] at he
  norm_num at he
  exact he

end Ensemble


end QuantumSwitch.Accuracy.Optimal.Moderate
