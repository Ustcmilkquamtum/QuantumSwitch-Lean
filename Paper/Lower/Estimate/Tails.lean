import Paper.Lower.Estimate.Plan

/-!
# The two exceptional isometries and the common tail estimate
-/

namespace QuantumSwitch.Paper.Lower.Estimate

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

open QuantumSwitch.Paper.Lower.Environment (RowBound ColumnBound Wide)

variable {E : Type} [Fintype E] [DecidableEq E]
  (S : Set (Haar.Frame E)) (j : ℕ)

def penalty (X : Pairs E) : ℝ :=
  (1/2 : ℝ)^j + (S ×ˢ Set.univ).indicator 1 X + (Set.univ ×ˢ S).indicator 1 X

theorem penalty_le (X : Pairs E) :
    (1/2 : ℝ)^j ≤ penalty S j X := by
  have hi (A : Set (Pairs E)) : 0 ≤ A.indicator (1 : Pairs E → ℝ) X :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  exact le_trans (le_add_of_nonneg_right (hi _)) (le_add_of_nonneg_right (hi _))

theorem penalty_bad (X : Pairs E) (h : X.1 ∈ S ∨ X.2 ∈ S) :
    1 ≤ penalty S j X := by
  have hp : 0 ≤ (1/2 : ℝ)^j := by positivity
  have hi (A : Set (Pairs E)) : 0 ≤ A.indicator (1 : Pairs E → ℝ) X :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rcases h with h|h
  · rw [penalty,Set.indicator_of_mem (show X ∈ S ×ˢ Set.univ from ⟨h,Set.mem_univ _⟩),Pi.one_apply]
    exact le_trans (le_add_of_nonneg_left hp) (le_add_of_nonneg_right (hi _))
  · rw [penalty,Set.indicator_of_mem (show X ∈ Set.univ ×ˢ S from ⟨Set.mem_univ _,h⟩),Pi.one_apply]
    exact le_add_of_nonneg_left (add_nonneg hp (hi _))

variable [Nonempty E]

theorem penalty_integrable (h : MeasurableSet S) :
    Integrable (penalty S j) (law E) :=
  ((integrable_const _).add ((integrable_const (1:ℝ)).indicator
    (h.prod MeasurableSet.univ))).add
    ((integrable_const (1:ℝ)).indicator (MeasurableSet.univ.prod h))

theorem mean_penalty (h : MeasurableSet S) :
    (∫ X, penalty S j X ∂law E) = (1/2 : ℝ)^j + 2 * unitaryHaarMeasure.real S := by
  have hi (A : Set (Pairs E)) (ha : MeasurableSet A) :
      Integrable (A.indicator (1 : Pairs E → ℝ)) (law E) :=
    (integrable_const (1:ℝ)).indicator ha
  have hl : MeasurableSet (S ×ˢ (Set.univ : Set (Haar.Frame E))) := h.prod MeasurableSet.univ
  have hr : MeasurableSet ((Set.univ : Set (Haar.Frame E)) ×ˢ S) := MeasurableSet.univ.prod h
  have hh : Integrable (fun X : Pairs E => (1/2 : ℝ)^j + (S ×ˢ Set.univ).indicator 1 X) (law E) :=
    (integrable_const _).add (hi _ hl)
  unfold penalty
  rw [integral_add hh (hi _ hr),
    integral_add (integrable_const ((1/2 : ℝ)^j)) (hi _ hl),integral_indicator_one hl,integral_indicator_one hr]
  simp [law,Measure.real,Measure.prod_prod,two_mul,add_assoc]

variable {T : Register} {R : Type} [Fintype R] [DecidableEq R] (ι : T ↪ T × R)
  (C : ℝ)

def bad : Set (Haar.Frame (T × R)) :=
  {U | ¬(RowBound (block (cols ι U)) C ∧ ColumnBound (block (cols ι U)) C)}

theorem pair_tail {q j : ℕ} (h : Wide C q (Fintype.card R) (j+1))
    (X : Pairs (T × R)) :
    TailBound (block (cols ι X.1)) q j (penalty (bad ι C) j X) ∧
    TailBound (block (cols ι X.2)) q j (penalty (bad ι C) j X) := by
  by_cases he : X.1 ∈ bad ι C ∨ X.2 ∈ bad ι C
  · exact ⟨Or.inl (penalty_bad _ _ X he),Or.inl (penalty_bad _ _ X he)⟩
  simp only [bad,Set.mem_ofPred_eq,not_or,not_not] at he
  exact ⟨Or.inr ⟨C,he.1.1,he.1.2,h,penalty_le _ _ X⟩,
    Or.inr ⟨C,he.2.1,he.2.2,h,penalty_le _ _ X⟩⟩

end

end QuantumSwitch.Paper.Lower.Estimate
