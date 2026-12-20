import Accuracy.Lower.Rare.History

/-!
# The retained physical histories

Keep the complete private flag pattern, including the distinction
between clean and replacement calls. Both count as activations.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT

abbrev Pattern (n : ℕ) := Fin n → Flag

variable {k r n m : ℕ}

def pattern (h : Fin n → Emission k) : Pattern n := Prod.fst ∘ h

def count (ω : Pattern n) := (atTimes Option.isSome ω).card

def trim (C : Protocol k n) (m : ℕ) : Vector C →ₗ[ℂ] Vector C where
  toFun v z := if count (pattern z.1.1) ≤ m then v z else 0
  map_add' v w := by funext z; by_cases h : count (pattern z.1.1) ≤ m <;> simp [h]
  map_smul' a v := by funext z; by_cases h : count (pattern z.1.1) ≤ m <;> simp [h]

theorem trim_bound (C : Protocol k n) (m : ℕ) (v : Vector C) :
    weight (trim C m v) ≤ weight v := by
  apply Finset.sum_le_sum
  intro z _
  change ‖if count (pattern z.1.1) ≤ m then v z else 0‖ ^ 2 ≤ _
  split <;> simp

theorem selected_norm [NeZero k] {E F H : Type} [Fintype E] [Fintype F] [Fintype H]
    {K : H → CMatrix (View k)} {A : Branches k E} {B : Branches k F}
    {P : Probability} {ε : ℝ} (h : Close K (ideal A B P) ε)
    (he : ε ≤ P.p^4) (b : Bit) : weight (selected K b) ≤ 2 * P.p^2 := by
  have ht := (abs_le.mp (h.selected_error b)).2
  have hn := pow_le_pow_of_le_one P.nonneg P.le_one (by decide : (2:ℕ) ≤ 4)
  linarith only [ht,hn,he]

private theorem projected_tail (C : Protocol k n) (v : State C) (d : Address) :
    weight (read C d v - trim C m (read C d v)) ≤
      ∑ z : Frame.Space C (Emission k) (Fin k),
        if m < (atTimes (active k) z.2.1).card then ‖v z‖^2 else 0 := by
  let f := fun z : Frame.Space C (Emission k) (Fin k) =>
    if m < (atTimes (active k) z.2.1).card then ‖v z‖^2 else 0
  have hf (z) : 0 ≤ f z := by
    unfold f
    split <;> positivity
  conv => rhs; rw [← (coordinates C).sum_comp f,Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun a => ∑ p : RecordSpace C, f (coordinates C (a,p)))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => hf _)) (Finset.mem_univ d))
  apply Finset.sum_congr rfl
  intro z _
  change ‖read C d v z - (if count (pattern z.1.1) ≤ m then read C d v z else 0)‖^2 =
    if m < count (pattern z.1.1) then ‖read C d v z‖^2 else 0
  by_cases h : count (pattern z.1.1) ≤ m
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem trim_error [NeZero k] (C : Protocol k n) (D : Positions n) (P : Probability)
    {A B : Branches k (Emission k)} (ha : A.active = active k) (hb : B.active = active k)
    (hm : 0 < m) (hn : 16*n*P.p ≤ m) (b : Bit) :
    let v := selected (physical C (filling D P A B)) b
    weight (v - trim C m v) ≤ ((4 : ℝ)⁻¹)^m := by
  let G := base D P A B
  have h := activation_tail (active k) (trajectory_mem C G b both)
    (trajectory_weight C G b both) P.nonneg (bounded D P ha hb) hm hn
  have he := (projected_tail (m := m) C (trajectory C G.family b both)
    (b,both,both)).trans h
  rw [read_trajectory] at he
  exact he

end QuantumSwitch.Accuracy.Lower.Rare
