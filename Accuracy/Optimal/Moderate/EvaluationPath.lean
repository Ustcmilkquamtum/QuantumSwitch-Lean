import Accuracy.Optimal.Moderate.Evaluation
import Accuracy.Optimal.Moderate.Recurrence

/-! # Computing the three prior averages from their summands -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open scoped Kronecker
namespace Prior
variable {k n : ℕ} {x : Draw k} {α p ε : ℝ} {hp : 0 ≤ p} {hu : p ≤ 1}
  {A B : Location k n} {X Y : Finset (Fin n)}

variable {D : Protocol k n} {R : Thresholds k}

variable {P Q : RecordOp k n} {m u : Pair k} {c : Packet D}

variable [NeZero k]
namespace Experiment

variable (E : Experiment D X Y p ε α) {j : ℕ} {l r : Pair k}

def probe (_E : Experiment D X Y p ε α) (x : Draw k) :=
  samples D (averaged D p X Y) Y α x

theorem eval_visible :
    Evaluation E.law (fun x => visible x (E.probe x)) E.visibleValue :=
  Evaluation.sum fun m => Evaluation.sum (E.eval_entrance m)

theorem eval_close (w : List Bool) :
    Evaluation E.law (fun x => closeForm X Y w (E.probe x)) (E.closeValue w) := by
  have h := (Evaluation.sum fun m => Evaluation.sum fun l =>
    Evaluation.sum fun u => E.sampled m u (pathOp X Y w m l u l)).mul (closeScale k w)
  refine h.val ?_
  apply congrArg (closeScale k w * ·)
  exact Finset.sum_congr rfl fun m _ => Finset.sum_comm

theorem eval_open (w : List Bool) :
    Evaluation E.law (fun x => openForm X Y w (coord x 0) (E.probe x)) (E.openValue w) := by
  have h := (Evaluation.sum fun m => Evaluation.sum fun l => Evaluation.sum fun u =>
    Evaluation.sum fun r => E.eval_mixed m u (pathOp X Y w m l u r) l r).mul (openScale k w)
  refine h.val ?_
  apply congrArg (openScale k w * ·)
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

theorem tested_visible (hk : 200 ≤ k) :
    p*α^2/8 ≤ E.visibleValue.re + C^2*(4*ε) := by
  have h : Gap E.visibleValue (E.law.mean (benchmark k p α)) (C^2*(4*ε)) := by
    rw [← E.eval_visible.eval]
    refine E.law.norm_mean_sub_le E.eval_visible.continuous (benchmark_continuous _ _ _) ?_
    intro x hx
    obtain ⟨G,H,hG,hH⟩ := hx.physical E.ha E.small
    exact E.tests.tester_error hG hH hx
  exact (benchmark_mean E.law hk E.tests.hp α).trans h.symm.re_lower

theorem tested_close (L : Limits R n p) (w : List Bool) :
    (E.closeValue w).re ≤ L.depth w.length := by
  refine (E.eval_close w).tested fun x hx => ?_
  obtain ⟨G,H,hG,hH⟩ := hx.physical E.ha E.small
  exact E.tests.close_bound L hG hH w

theorem tested_open (L : Limits R n p) (w : List Bool) :
    (E.openValue w).re ≤ (k:ℝ)^2*C^2*L.depth w.length := by
  refine (E.eval_open w).tested fun x hx => ?_
  obtain ⟨G,H,hG,hH⟩ := hx.physical E.ha E.small
  exact E.tests.open_bound L hG hH hx w

theorem tested_first (L : Limits R n p) {a : ℝ} (ha : 0 < a)
    (hb : L.halfPrice ε a ≤ a*p/32) :
    (E.closeValue []).re ≤ p/32 := by
  refine (E.eval_close []).upper fun x hx => ?_
  obtain ⟨G,H,hG,hH⟩ := hx.physical E.ha E.small
  exact E.tests.average_small L hG hH ha hb

theorem tested_initial :
    E.visibleValue.re ≤ α^2 * (E.openValue []).re +
      (k:ℝ)^4 * (leak k n 0 + (k:ℝ)^2 * leak k n 1) := by
  simpa only [← Complex.ofReal_pow,Complex.re_ofReal_mul] using E.initial_gap.re_lower

theorem tested_step (w : List Bool) :
    (E.openValue w).re ≤ (E.closeValue w).re +
      α^2*((E.openValue (true::w)).re + (E.openValue (false::w)).re) +
      (k:ℝ)^8 * (leak k n (2*w.length+2) + 2*((k:ℝ)^2 * leak k n (2*w.length+3))) := by
  simpa only [← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.add_re,stepLeak] using
    (E.step_gap w).re_lower


end Experiment

end Prior

end QuantumSwitch.Accuracy.Optimal.Moderate
