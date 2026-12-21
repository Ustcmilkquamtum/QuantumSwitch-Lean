import Accuracy.Optimal.Moderate.BankLabels
import Accuracy.Optimal.Shared.Rank

/-!
# Dimension spent by each stage

The count is maintained on the actual submitted list. This allows us
to charge the exceptional high-count histories at the end of the scan.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

namespace Thresholds

variable {k n : ℕ} [NeZero k] (R : Thresholds k)

def choose (d : Bit) (z : Config k) : Bank k := if d = 0 then z.1 else z.2
def threshold (d : Bit) : ℕ := if d = 0 then R.first else R.second

omit [NeZero k] in
theorem threshold_ge (d : Bit) : k ≤ R.threshold d := by
  unfold threshold
  split
  · exact R.hfirst
  · exact R.hsecond

def usage (d : Bit) (z : Config k) :=
  (1 - (choose d z).Q).rank * R.threshold d + (choose d z).len

theorem step_usage (d : Bit) (z : Config k) (f : Flag) (r : R.Outcome z (taskAt f)) :
    R.usage d (R.after z (taskAt f) r) ≤
      R.usage d z + if f = (true,.inl d) then 1 else 0 := by
  revert r
  by_cases hf : f = (true,.inl 0)
  · subst f
    rw [task_first]
    intro r
    fin_cases d
    · exact (z.1.rule R.first).route_rank z.1.Q r
    · exact le_rfl
  by_cases hg : f = (true,.inl 1)
  · subst f
    rw [task_second]
    intro r
    fin_cases d
    · exact le_rfl
    · exact (z.2.rule R.second).route_rank z.2.Q r
  have he : taskAt f = .idle := by simp [taskAt,hf,hg]
  rw [he]
  intro _
  exact Nat.le_add_right _ _

theorem next_active (d : Bit) (z : Config k) (j : Job) (r : R.Outcome z j) :
    (choose d (R.after z j r)).Q * (choose d z).Q = (choose d (R.after z j r)).Q := by
  by_cases hd : d = 0
  · cases j with
    | first => simp only [choose,hd,ite_true]; exact z.1.active r
    | second | idle => simp only [choose,hd,ite_true]; exact z.1.proj.isIdempotentElem.eq
  · cases j with
    | second => simp only [choose,hd,ite_false]; exact z.2.active r
    | first | idle => simp only [choose,hd,ite_false]; exact z.2.proj.isIdempotentElem.eq

variable (C : Protocol k n) (D : Fin n → Geometry k)

theorem history_usage (d : Bit) {m : ℕ} (hm : m ≤ n) (a : (R.scan C D m).Index) :
    R.usage d ((R.scan C D m).state a) ≤ ((R.scan C D m).eligible d a).card := by
  induction m with
  | zero =>
    revert a
    unfold scan
    rw [Ensemble.run_zero]
    intro a
    simp [usage,choose,Bank.initial,Ensemble.eligible,instrument]
  | succ m ih =>
    revert a
    unfold scan
    rw [Ensemble.run_succ (R.instrument n) C D hm]
    intro a
    dsimp only [Ensemble.advance,Ensemble.eligible] at a ⊢
    obtain ⟨i,f,r⟩ := a
    let s : Fin n := ⟨m,hm⟩
    let I := (R.scan C D m).eligible d i
    have hs : s ∉ I := fun h => Nat.lt_irrefl m
      (Ensemble.selected_lt (t := s) (R.instrument n) C D m i
        ((R.instrument n).tagEvent (true,.inl d)) h)
    refine (R.step_usage d ((R.scan C D m).state i) f r).trans ?_
    have hi := ih (Nat.le_of_succ_le hm) i
    change R.usage d ((R.scan C D m).state i) + _ ≤
      (submit (decide (f = (true,.inl d))) s I).card
    by_cases hf : f = (true,.inl d)
    · rw [decide_eq_true hf,submit,ite_eq_left (show true = true from rfl),Finset.card_insert_of_notMem hs,ite_eq_left hf]
      exact Nat.add_le_add_right hi _
    · rw [decide_eq_false hf,submit,ite_eq_right Bool.false_ne_true,ite_eq_right hf,Nat.add_zero]
      exact hi

theorem history_rank (d : Bit) {m : ℕ} (hm : m ≤ n) (a : (R.scan C D m).Index) :
    (1 - (choose d ((R.scan C D m).state a)).Q).rank * R.threshold d ≤
      ((R.scan C D m).eligible d a).card :=
  (Nat.le_add_right _ _).trans (R.history_usage C D d hm a)

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
