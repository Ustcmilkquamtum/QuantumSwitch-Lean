import Paper.Lower.Sharp.Joint

/-! # Identifying the signal with the observable on the original circuit -/

namespace QuantumSwitch.Paper.Lower.Sharp

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QIT Matrix MeasureTheory
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Paper.Lower.Flags
open QuantumSwitch.Haar (bvalue cols Pairs law StiefelArray order0 order1 gram0 gram1 Coeffs)
open scoped ComplexConjugate Matrix.Norms.L2Operator
open Estimate
noncomputable section

variable {T : Register} {M N : ℕ} {c : SwitchCircuit T M N}

section

variable [Nonempty T] {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    {n q : ℕ} (L : Plan T R q n) (ι : T ↪ T × R)

/-- Physical output for one pair of independent Haar draws. No simulator
guarantee or computational access to the sampled isometries is used. -/
def observation (c : SwitchCircuit T M N) (ι : T ↪ T × R)
    (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (X : Pairs (T × R)) : ℝ :=
  expect (c.output
    (mixed η h₀ h₁ (cols ι X.1) (Haar.cols_iso ι X.1))
    (mixed η h₀ h₁ (cols ι X.2) (Haar.cols_iso ι X.2))).map
    (probe T) (observable (cols ι X.1) (cols ι X.2))

omit [Nonempty R] in
theorem measured_eq (h : L.Realizes c) (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    measured L ι η = observation c ι η h₀ h₁ := by
  funext X
  unfold observation measured Plan.signal
  rw [← h,observed L.c L.ρ L.A L.B (probe T) _ _ L.cover (Haar.cols_iso ι X.1)
    (Haar.cols_iso ι X.2) η h₀ h₁,avg_mul]
  rfl

theorem meanSignal_eq (h : L.Realizes c) (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) :
    Integrable (observation c ι η h₀ h₁) (law (T × R)) ∧
    meanSignal L ι η = ∫ X, observation c ι η h₀ h₁ X ∂law (T × R) := by
  rw [← measured_eq L ι h η h₀ h₁]
  exact ⟨measured_integrable L ι η,rfl⟩

end

variable {r : ℕ} {f g : ℝ → ℝ}

theorem FromCircuit.integral (h : FromCircuit c r f) :
    ∃ (_ : Nonempty T), ∃ (_ : Nonempty (Fin r)), ∃ ι : T ↪ T × Fin r,
      ∀ (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1),
      Integrable (observation c ι η h₀ h₁) (law (T × Fin r)) ∧
      f η = ∫ X, observation c ι η h₀ h₁ X ∂law (T × Fin r) := by
  obtain ⟨hT,hR,ι,L,hL,hf⟩ := h
  refine ⟨hT,hR,ι,?_⟩
  intro η h₀ h₁
  rw [hf η]
  exact meanSignal_eq L ι hL η h₀ h₁

theorem FromJoint.fromCircuit (h : FromJoint c r f g) : FromCircuit c r f := by
  obtain ⟨hT,hR,ι,L,hL,hfg,_⟩ := h
  exact ⟨hT,hR,ι,L,hL,fun η => (hfg η).1⟩

end

end QuantumSwitch.Paper.Lower.Sharp
