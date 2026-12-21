import Accuracy.Optimal.Moderate.Conditional
import Accuracy.Optimal.Moderate.Admissible

/-!
# A physical prefix estimate on all retained histories
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Function
open scoped Kronecker

namespace Ensemble

variable {k n : ℕ} [NeZero k] {X Y : Register} {M : Machine k n}
  {C : Comb (Wire k) X Y n} {E : Ensemble M C} {D : Fin n → Geometry k}
  {b : Base (Wire k) (Private k) n} {s t : Fin n} {v : State C}

variable [DecidableEq (Space C (Private k) (Fin k))] {p : ℝ}

def eligible (E : Ensemble M C) (d : Bit) := E.selected (M.tagEvent (true,.inl d))

def moment (E : Ensemble M C) (d : Bit) (H : Option Bool) (r : ℕ) (u : State C) :=
  ∑ i, moments H (E.eligible d i) r (E.vector i u)

omit [NeZero k] in
theorem moment_zero (E : Ensemble M C) (d : Bit) (H : Option Bool) (u : State C) :
    E.moment d H 0 u = E.total u := by
  simp only [moment,moments_zero,total]

theorem seed_moment (M : Machine k n) (C : Comb (Wire k) X Y n)
    [DecidableEq (Space C (Private k) (Fin k))] (d : Bit) (H : Option Bool) (r : ℕ) (u : State C) :
    (seed M C).moment d H (r+1) u = 0 := by
  unfold moment
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [moments,Finset.powersetCard_eq_empty.mpr (by simp [eligible]),Finset.sum_empty]

theorem advance_moment {D : Geometry k} {V : Basis k} (hp : 0 ≤ p)
    (hb : b.family s = query D.L p V) (hv : ∀ i, Before b s (E.vector i v))
    (d : Bit) (H : Option Bool) (hs : ∀ i, s ∉ E.eligible d i) (r : ℕ) :
    (E.advance s D).moment d H (r+1) v ≤
      E.moment d H (r+1) v + costs H k (rate p d / 4) r * E.moment d H r v := by
  rw [moment,advance_sum,moment,moment,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he := Machine.conditional hp hb (hv i) d H (hs i) r
  rw [Fintype.sum_sigma] at he
  exact he

theorem prefix_moment (M : Machine k n) (hp : 0 ≤ p)
    (hb : ∀ s, ∃ V, b.family s = query (D s).L p V)
    (hv : v ∈ sector C (Fin k) (b.before 0)) (d : Bit) (H : Option Bool)
    {m : ℕ} (hm : m ≤ n) (r : ℕ) :
    (run M C D m).moment d H r v ≤
      growth (costs H k (rate p d / 4)) m r * weight v := by
  induction m generalizing r with
  | zero =>
    rw [run_zero]
    cases r with
    | zero => rw [moment_zero,seed_total,growth_zero,one_mul]
    | succ r => rw [seed_moment M C,growth_init,zero_mul]
  | succ m ih =>
    let s : Fin n := ⟨m,hm⟩
    refine growth_step (T := fun r => (run M C D (m+1)).moment d H r v)
      (S := fun r => (run M C D m).moment d H r v) (costs_nonneg H k (div_nonneg (rate_nonneg hp d) (by norm_num)))
      (ih (Nat.le_of_succ_le hm)) ?_ ?_ r
    · rw [moment_zero,moment_zero,run_total M C D hm,
        run_total M C D (Nat.le_of_succ_le hm)]
    · intro j
      rw [run_succ M C D hm]
      obtain ⟨V,hV⟩ := hb s
      refine advance_moment hp hV ?_ d H ?_ j
      · intro i
        refine scan_before M D (chronology n m) ?_ i ?_
        · exact fun t ht => (mem_chronology t m).mp ht
        · exact sector_mono (fun _ hu i _ => hu i (Nat.zero_le _)) hv
      · intro i hi
        have ht := scan_selected M C D (M.tagEvent (true,.inl d)) (chronology n m) i s hi
        exact Nat.lt_irrefl m ((mem_chronology s m).mp ht)

end Ensemble


end QuantumSwitch.Accuracy.Optimal.Moderate
