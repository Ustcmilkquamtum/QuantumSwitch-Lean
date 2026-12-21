import Accuracy.Optimal.Moderate.HistoryBound

/-!
# Terminal operations on a purified scan

A terminal contraction may act on the physical output after the private
flags have been coherently retained. It commutes with all private tests.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared Equiv Function

variable {k n : ℕ} [NeZero k] {X Y : Register} {p : ℝ}
  {C : Comb (Wire k) X Y n} {b : Base (Wire k) (Private k) n}
  [DecidableEq (Space C (Private k) (Fin k))]
  {s t : Fin n} {D : Geometry k} {V : Basis k} {A B : Type}

def terminal (C : Comb (Wire k) X Y n) (N : CMatrix Y) (w : Batch C A) : Batch C A :=
  fun p => outMap C (Private k) (Fin k) N (entry w p.1 p.2.1) p.2.2

omit [NeZero k] [DecidableEq (Space C (Private k) (Fin k))] in
theorem terminal_entry (N : CMatrix Y) (w : Batch C A) (x : Pairs n k) (a : A) :
    entry (terminal C N w) x a = outMap C (Private k) (Fin k) N (entry w x a) := rfl

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem terminal_read (N : CMatrix Y) (s : Fin n) (D : Geometry k) (f : Flag) (w : Batch C A) :
    terminal C N (readSlot C s D f w) = readSlot C s D f (terminal C N w) := by
  funext ⟨x,a,z⟩
  change entry (terminal _ _ _) x a z = entry (readSlot _ _ _ _ _) x a z
  rw [terminal_entry,readSlot_entry,readSlot_entry,terminal_entry,recordOp,outMap_touch]

variable [Fintype A]

omit [NeZero k] [DecidableEq (Space C (Private k) (Fin k))] in
theorem terminal_stageX (N : CMatrix Y) (s : Fin n) (M : Matrix (Fin k × B) (Fin k × A) ℂ)
    (w : Batch C A) :
    terminal C N (stageX s M w) = stageX s M (terminal C N w) := by
  funext ⟨x,a,z⟩
  change entry (terminal _ _ _) x a z = entry (stageX _ _ _) x a z
  simp only [terminal_entry,stageX_entry,map_sum,map_smul]

omit [NeZero k] [DecidableEq (Space C (Private k) (Fin k))] in
theorem terminal_bound {N : CMatrix Y} (hN : Bound 1 N) (w : Batch C A) :
    weight (terminal C N w) ≤ weight w := by
  have h (u : Batch C A) : weight u = ∑ x, ∑ a, weight (entry u x a) := by
    rw [sheet_weight]
    exact Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)
  rw [h,h w]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => by
    rw [terminal_entry]
    simpa only [one_mul] using outMap_bound hN (entry w x a)

omit [NeZero k] in
theorem terminal_avg [DecidableEq A] (N : CMatrix Y) (whole : Bool) (I : Finset (Fin n))
    (w : Batch C A) :
    averaging whole I (terminal C N w) = terminal C N (averaging whole I w) := by
  funext ⟨x,a,z⟩
  change entry (averaging _ _ _) x a z = entry (terminal _ _ _) x a z
  simp only [terminal_entry,entry_avg,map_sum,map_smul]

omit [NeZero k] in
theorem terminal_moments [DecidableEq A] {N : CMatrix Y} (hN : Bound 1 N)
    (H : Option Bool) (I : Finset (Fin n)) (r : ℕ) (w : Batch C A) :
    moments H I r (terminal C N w) ≤ moments H I r w := by
  refine Finset.sum_le_sum fun J _ => ?_
  cases H with
  | none => exact terminal_bound hN w
  | some whole => rw [statistic,terminal_avg]; exact terminal_bound hN _

namespace Ensemble

omit [DecidableEq (Space C (Private k) (Fin k))] in
theorem scan_terminal (M : Machine k n) (D : Fin n → Geometry k) (l : List (Fin n))
    (i : (scan M C D l).Index) (N : CMatrix Y) (v : State C) :
    (scan M C D l).vector i (outMap C (Private k) (Fin k) N v) =
      terminal C N ((scan M C D l).vector i v) := by
  induction l with
  | nil =>
    revert i
    rw [scan]
    intro i
    funext ⟨x,a,r,h,z,y⟩
    by_cases he : x = 0 ∧ a = M.initial <;> simp [seed,terminal,entry,outMap_apply,he]
  | cons s l ih =>
    revert i
    rw [scan]
    intro i
    dsimp only [advance] at i ⊢
    rw [ih,terminal_stageX,terminal_read]

theorem run_terminal_moment (M : Machine k n) (D : Fin n → Geometry k) (m : ℕ)
    {N : CMatrix Y} (hN : Bound 1 N) (v : State C) (d : Bit) (H : Option Bool) (r : ℕ) :
    (run M C D m).moment d H r (outMap C (Private k) (Fin k) N v) ≤
      (run M C D m).moment d H r v := by
  unfold run
  refine Finset.sum_le_sum fun i _ => ?_
  rw [scan_terminal]
  exact terminal_moments hN _ _ _ _

end Ensemble


end QuantumSwitch.Accuracy.Optimal.Moderate
