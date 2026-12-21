import Accuracy.Optimal.Shared.Calibration.Link

/-! # A single orientation tuple for every level and every admissible mask -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame Gaussian

variable {k n : ℕ} [NeZero k] [NeZero n] {c : ℝ} {Ω : Set (Orient (Pair k) n)}
  {s : ℕ → Finset (Cuts k n)} {p : Orient (Pair k) n}

theorem uniform_choice (hΩ : MeasurableSet Ω)
    (hw : (draws (Pair k) n).real Ωᶜ ≤ Real.exp (-1024*k))
    (h : ∀ p ∈ Ω, Robust c p) (hs : ∀ j, Grid c j (s j)) :
    ∃ p ∈ Ω, ∀ j ≤ k, Level j (s j) (s (j-1)) p := by
  let μ := draws (Pair k) n
  obtain ⟨_,hh⟩ := quarter_exp (k:=k) NeZero.one_le
  by_contra! hn
  let F := fun j => {p | p ∈ Ω ∧ ¬Level j (s j) (s (j-1)) p}
  have hi : μ.real Ω ≤ 1/4 := by
    refine (union_bound (s:=Finset.range (k+1)) F ?_
      (fun j _ => level_tail hΩ hw h (hs j) (hs (j-1)))).trans (chain_cost NeZero.one_le)
    intro p hp hp'
    obtain ⟨j,hj,he⟩ := hn p hp'
    exact hp j (Finset.mem_range.mpr (by omega)) ⟨hp',he⟩
  have hg := measureReal_union_le (μ:=μ) Ω Ωᶜ
  rw [Set.union_compl_self,probReal_univ] at hg
  have hl : μ.real Ωᶜ ≤ 1/4 := hw.trans hh
  linarith

def unitCost (n : ℕ) : ℝ := 16 * bump n * 30000
def unitDebt (n : ℕ) : ℝ := 30000 * spread n * (30*n+10)

theorem unitCost_pos (n : ℕ) : 0 < unitCost n :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (bump_ge n))) (by norm_num)

theorem unitDebt_pos (n : ℕ) : 0 < unitDebt n :=
  mul_pos (mul_pos (by norm_num) (spread_pos n)) (by positivity)

def decay (j : ℕ) : ℝ := (j+1) * step j

theorem cost_le (k n j : ℕ) : cost k n j ≤ decay j * (unitCost n / Real.sqrt k) := by
  have hs := step_pos j
  have h := unitCost_pos n
  have hi : step j ≤ decay j := le_mul_of_one_le_left hs.le
    (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  refine (show cost k n j = step j * (unitCost n / Real.sqrt k) by
    unfold cost notice unitCost rate
    ring).trans_le (mul_le_mul_of_nonneg_right hi (by positivity))

theorem debt_eq (n j : ℕ) : debt n j = decay j * unitDebt n := by
  unfold debt decay unitDebt rate magnitude
  push_cast
  ring

theorem decay_sum (j : ℕ) : ∑ i ∈ Finset.range (j+1), decay i ≤ 4 := by
  have h (m : ℕ) : ∑ i ∈ Finset.range m, decay i = 4-2*(m+2)*step m := by
    induction m with
    | zero => simp; norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,step_succ,decay]
      push_cast
      ring
  rw [h]
  exact sub_le_self _ (mul_nonneg (by positivity) (step_pos _).le)

omit [NeZero n] in
theorem center_link (P : ℕ → Cuts k n) (hP : ∀ j, Admissible c (P j)) (a d : Fin n) (j : ℕ) :
    ∑ i ∈ Finset.range (j+1), centerAt (link i (P i) (P (i-1)) a d) p =
      centerAt (response (P j) a d) p := by
  induction j with
  | zero => simp [link]
  | succ j ih =>
    rw [Finset.sum_range_succ,ih,link,ite_eq_right (Nat.succ_ne_zero _),
      Nat.succ_sub_one]
    unfold centerAt increment
    rw [integral_sub (response_integrable (hP (j+1)) a d)
      (response_integrable (hP j) a d)]
    abel

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
