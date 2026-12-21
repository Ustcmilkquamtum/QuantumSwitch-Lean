import Accuracy.Optimal.Moderate.CenterMass
import Accuracy.Optimal.Moderate.FirstBell
import Accuracy.Optimal.Moderate.GateMass

/-! # Matrix units on a second-stage test and their conditional cost -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

variable {b : Base (Wire k) (Private k) n} {K : Oracle k}
  {u v : State C} {D : Fin n → Geometry k}

namespace Flow

variable [NeZero k] {F G H I : Flow M C}

variable {d : Bit} {e : M.Event} {p : ℝ} {W : Basis k}

def mark (e : M.Event) (s : Fin n) (l q : Pair k) : Module.End ℂ (Flow M C) :=
  centered (half s) q * unit (stored s) l * gate e s

omit [NeZero k] in
theorem mark_apply (e : M.Event) (s : Fin n) (l q : Pair k) (F : Flow M C) :
    mark e s l q F = centered (half s) q (unit (stored s) l (gate e s F)) := rfl

omit [NeZero k] in
theorem mark_swap (e : M.Event) (s : Fin n) (l q : Pair k) (F : Flow M C) :
    mark e s l q F = unit (stored s) l (centered (half s) q (gate e s F)) :=
  centered_unit (by simp [half,stored]) _ _ _

theorem mark_local (e : M.Event) (hs : s.val < m) (l q : Pair k) :
    Local m (mark (C := C) e s l q) :=
  ((centered_local hs q).mul (first_local hs l)).mul (gate_local e hs)

omit [NeZero k] in
theorem mark_adj (e : M.Event) (s : Fin n) (l q : Pair k) (F G : Flow M C) :
    overlap (F E) (mark e s l q G E) = overlap (mark e s l.swap q.swap F E) (G E) := by
  rw [mark_apply,centered_adj,unit_adj,gate_adj,mark_swap,centered_gate,unit_gate]

omit [NeZero k] in
theorem mark_firstBell (a e : M.Event) (hst : s ≠ t) (l q : Pair k) (F : Flow M C) :
    mark e s l q (firstBell a t F) = firstBell a t (mark e s l q F) := by
  rw [mark_apply,mark_apply,← firstBell_gate,unit_firstBell a
    (by simp [stored,ref]) (by simp [stored,hst]),centered_firstBell]

omit [NeZero k] in
theorem mark_centered (e : M.Event) (hst : s ≠ t) (l q a : Pair k) (F : Flow M C) :
    mark e s l q (centered (half t) a F) = centered (half t) a (mark e s l q F) := by
  rw [mark_apply,mark_apply,← centered_gate,← centered_unit (by simp [half,stored]),
    centered_comm (show half s ≠ half t by simp [half,hst])]

theorem mark_pulse (hp : 0 ≤ p) (hb : b.family s = query (D s).L p W)
    (he : Announces e s 1) (hF : Early D b s F) (hf : ∀ t : Fin n, s < t → Early D b t F)
    (l q : Pair k) : Pulse D b s (mark e s l q F) := by
  refine Pulse.tested hp hb he (watch_first (watch hF he) l) ?_ q
  intro t ht
  exact (first_local ht l).keeps le_rfl ((gate_local e ht).keeps le_rfl (hf t ht))

theorem mark_bound (hp : 0 ≤ p) (hb : b.family s = query (D s).L p W)
    (he : Announces e s 1) (hF : Early D b s F) :
    ∑ l, ∑ q, magnitude D (mark e s l q F) ≤ 4 * p * (k : ℝ)^2 * magnitude D F := by
  let E := finish M C D
  refine le_trans (Finset.sum_le_sum fun l _ => centered_total E (half s) (unit (stored s) l
    (gate e s F))) ?_
  rw [← Finset.mul_sum,unit_total]
  have h := mul_le_mul_of_nonneg_left (gate_rare hp hb he hF)
    (by positivity : 0 ≤ 4 * (k : ℝ)^2)
  unfold magnitude at *
  unfold E
  linarith only [h]

theorem mark_row (hp : 0 ≤ p) (hb : b.family s = query (D s).L p W)
    (he : Announces e s 1) {U : Pair k → Flow M C} (hU : ∀ q, Early D b s (U q)) :
    ∑ l, magnitude D (∑ q, mark e s l q (U q)) ≤ p * ∑ q, magnitude D (U q) := by
  let E := finish M C D
  have h (l : Pair k) :
      magnitude D (∑ q, mark e s l q (U q)) ≤
        (k : ℝ)⁻¹ * ∑ q, magnitude D (unit (stored s) l (gate e s (U q))) := by
    rw [magnitude,Finset.sum_apply]
    exact fresh_column hp hb s.isLt le_rfl (fun q => watch_first (watch (hU q) he) l)
  refine (Finset.sum_le_sum fun l _ => h l).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  unfold magnitude
  rw [unit_total,← mul_assoc,inv_mul_cancel₀ (show (k : ℝ) ≠ 0 by exact_mod_cast NeZero.ne k),one_mul]
  exact gate_rare hp hb he (hU q)

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
