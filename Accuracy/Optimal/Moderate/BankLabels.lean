import Accuracy.Optimal.Moderate.Occurrence

/-! # The successful, failed, and total test lists -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

namespace Thresholds

variable {k n : ℕ} [NeZero k] (R : Thresholds k)

theorem mark_union (z : Config k) (j : Job) (r : R.Outcome z j) (d : Bit) :
    R.mark .both d z j r = true ↔
      R.mark .pass d z j r = true ∨ R.mark .fail d z j r = true := by
  cases j with
  | idle => simp [mark]
  | first | second => cases r <;> simp [mark,Selection.includes,Routing.isTest,failed,tested]

theorem mark_tag (p : Selection) (d : Bit) (z : Config k) (f : Flag)
    (r : R.Outcome z (taskAt f)) (he : R.mark p d z (taskAt f) r = true) :
    f = (true,.inl d) := by
  revert r
  by_cases hf : f = (true,.inl 0)
  · subst f
    rw [task_first]
    intro r he
    simp only [mark,Bool.and_eq_true,decide_eq_true_eq] at he
    rw [he.1]
  by_cases hg : f = (true,.inl 1)
  · subst f
    rw [task_second]
    intro r he
    simp only [mark,Bool.and_eq_true,decide_eq_true_eq] at he
    rw [he.1]
  have he : taskAt f = .idle := by simp [taskAt,hf,hg]
  rw [he]
  intro r hh
  simp [mark] at hh

abbrev scan (C : Protocol k n) (D : Fin n → Geometry k) (m : ℕ) :=
  Ensemble.run (R.instrument n) C D m

variable {C : Protocol k n} {D : Fin n → Geometry k} {m : ℕ}

abbrev sites (p : Selection) (d : Bit) (i : (R.scan C D m).Index) :=
  (R.scan C D m).selected (R.pick n p d) i

theorem sites_eligible (hm : m ≤ n) (p : Selection) (d : Bit)
    (i : (R.scan C D m).Index) :
    R.sites p d i ⊆ (R.scan C D m).eligible d i := by
  apply Ensemble.selected_mono _ _ _ hm i
  intro z t f r h
  exact decide_eq_true (R.mark_tag p d z f r h)

theorem sites_union (hm : m ≤ n) (d : Bit) (i : (R.scan C D m).Index) :
    R.sites .both d i = R.sites .pass d i ∪ R.sites .fail d i := by
  ext t
  rw [Finset.mem_union]
  by_cases ht : t.val < m
  · obtain ⟨z,f,r,hf⟩ := Ensemble.decision (R.instrument n) C D hm i ht
    unfold sites scan
    rw [hf,hf,hf]
    exact R.mark_union z (taskAt f) r d
  · have hn (p : Selection) : t ∉ R.sites p d i := fun h =>
      ht (Ensemble.selected_lt (R.instrument n) C D m i (R.pick n p d) h)
    simp [hn]

theorem sites_disjoint (hm : m ≤ n) (p q : Selection) (i : (R.scan C D m).Index) :
    Disjoint (R.sites p 0 i) (R.sites q 1 i) :=
  (Ensemble.eligible_disjoint (R.instrument n) C D hm i).mono
    (R.sites_eligible hm p _ i) (R.sites_eligible hm q _ i)

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
