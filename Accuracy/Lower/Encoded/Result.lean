import Accuracy.Lower.Encoded.Uniform
import Accuracy.Lower.Encoded.Lift

/-! # S5.4. Deterministic simulation on the encoded family -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT

set_option synthInstance.maxSize 4096

def EncodedBound (α C c : ℝ) : Prop :=
  ∀ (k : ℕ) [NeZero k] (P : Probability), 0 < P.p → ∀ (T : Register)
    (V : ReferenceIsometry (Code k) T) (σ : State (Code k)),
    ∃ M N : ℕ, M + N ≤ 2 * ⌈2 * (⌈α*(k:ℝ)^2⌉₊:ℝ) / P.p⌉₊ + 2 ∧
    ∃ d : SwitchCircuit T M N, ∀ A B : Channel (Fin k) (Fin k),
      CompleteBound
        (d.output (reset V σ (oracle P 0 A)) (reset V σ (oracle P 1 B)))
        (qSwitch (reset V σ (oracle P 0 A)) (reset V σ (oracle P 1 B)))
        (C * (P.p^4 + Real.exp (-c*(k:ℝ))))

theorem encoded_family (α : ℝ) (ha : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ EncodedBound α C c := by
  obtain ⟨C,c,hC,hc,H⟩ := code_uniform α ha
  refine ⟨C,c,hC,hc,?_⟩
  intro k _ P hp T V σ
  obtain ⟨d,hd⟩ := H k P hp
  obtain ⟨f,hf⟩ := lift_circuit (a := Wire k) (b := T) (n := attempts P (size α k)) V σ d
  refine ⟨calls α k P,calls α k P,(calls_eq α k P).le,f,?_⟩
  intro A B
  exact hf (oracle P 0 A) (oracle P 1 B) _ (by positivity) (hd A B)

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
