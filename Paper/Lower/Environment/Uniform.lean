import Paper.Lower.Environment.Random

/-! # Uniform bounds for the probabilities of the two environment tests -/

open QIT MeasureTheory Matrix QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Young
noncomputable section
namespace QuantumSwitch.Paper.Lower.Environment

variable {T : Register} {R : Type} [Fintype R] [DecidableEq R]

/-- We index the two tests by the cutoff k. They detect a row or column of
length at least k+1. The input vector may have arbitrary mass. -/
def Simultaneous (A : R → CMatrix T) (C : ℝ) : Prop :=
  ∀ {X Y : Register} {E Z : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    [Fintype Z] [DecidableEq Z] {n s : ℕ} (c : Comb T X Y n)
    (v : Space c E Z → ℂ) (b : Base T E n) (ρ : R ↪ E) (e : Fin s ↪o Fin n),
    (∀ i, b.family (e i) = embed ρ A) → v ∈ sector c Z (b.before 0) → ∀ k : ℕ,
    let x := weight (lift c ρ e (1 - rowCut R s k) v)
    let y := weight (lift c ρ e (1 - colCut R s k) v)
    x ≤ (s.choose (k+1) : ℝ) * (Fintype.card R + (k+1) - 1).choose (k+1) *
      (C / Fintype.card R)^(k+1) * weight v ∧
    y ≤ s.choose (k+1) * (C^(k+1) / (k+1).factorial) * weight v ∧
    (Wide C s (Fintype.card R) (k+1) →
      x ≤ (1/2:ℝ)^(k+1) * weight v ∧ y ≤ (1/2:ℝ)^(k+1) * weight v)

theorem uniform_tails [Nonempty T] [Nonempty R] (ι : T ↪ T × R)
    (hr : 1000 ≤ Fintype.card R) (hk : Fintype.card R ≤ Fintype.card T)
    {C : ℝ} (hC : 65536 ≤ C) :
    ∃ S : Set (Haar.Frame (T × R)), MeasurableSet S ∧
      unitaryHaarMeasure.real S ≤ C * Real.exp (-(Fintype.card T:ℝ)) ∧
      ∀ U ∉ S, Simultaneous (Pattern.block (Haar.cols ι U)) C := by
  refine ⟨_,haar_measurable ι C,haar_bad ι hr hk hC,?_⟩
  intro U hU
  obtain ⟨h₁,h₂⟩ := not_not.mp hU
  intro X Y E Z _ _ _ _ _ n s c v b ρ e he hv k
  exact ⟨row_tail e he hv h₁ k,column_tail e he hv h₂ k,one_sided e he hv h₁ h₂⟩

end QuantumSwitch.Paper.Lower.Environment
