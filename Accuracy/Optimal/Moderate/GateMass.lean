import Accuracy.Optimal.Moderate.Pulse

/-! # Rate of a fresh successful test on an arbitrary past vector -/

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

theorem gate_fresh (hp : 0 ≤ p) (hb : b.family s = query (D s).L p W)
    (he : Announces e s d) (hF : Early D b s F) :
    magnitude D (gate e s F) ≤ rate p d / 4 * magnitude D F := by
  have hs : s.val+1 ≤ n := s.isLt
  let E := Ensemble.run M C D s.val
  rw [magnitude,magnitude,suffix_weight (watch hF he).1 hs le_rfl,
    suffix_weight hF.left s.isLt.le le_rfl,Ensemble.run_succ _ _ _ s.isLt,
    Ensemble.split_weight,Ensemble.advance_sum,Ensemble.split_weight,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (fresh_count (M := M) (z := E.state i) hp hb (hF.pair i).before d)
  have hx : F (E.advance s (D s)) = E.passage s (D s) (F E) := (hF.left s le_rfl).2
  have hn : s ∉ E.selected e i := fun h =>
    Nat.lt_irrefl _ (Ensemble.selected_lt M C D _ i e h)
  have hj (f : Flag) (r : M.Outcome (E.state i) s f) :
      s ∈ (E.advance s (D s)).selected e ⟨i,f,r⟩ → f = (true,.inl d) := by
    intro hg
    refine he (E.state i) f r ?_
    change s ∈ submit (e (E.state i) s f r) s (E.selected e i) at hg
    by_contra ha
    exact hn (by simpa only [submit,ite_eq_right ha] using hg)
  rw [Finset.sum_eq_single_of_mem (true,.inl d) (Finset.mem_univ _)]
  · refine Finset.sum_le_sum fun r _ => ?_
    rw [gate_part]
    split
    · rw [hx,Ensemble.part_passage]
    · rw [weight_zero]; exact weight_nonneg _
  · intro f _ hf
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [gate_part,ite_eq_right (fun hh => hf (hj f r hh)),weight_zero]

theorem gate_rare (hp : 0 ≤ p) (hb : b.family s = query (D s).L p W)
    (he : Announces e s 1) (hF : Early D b s F) :
    magnitude D (gate e s F) ≤ p * magnitude D F := by
  refine (gate_fresh hp hb he hF).trans (mul_le_mul_of_nonneg_right ?_ (weight_nonneg _))
  simp only [rate]
  norm_num
  linarith

end Flow

end QuantumSwitch.Accuracy.Optimal.Moderate
