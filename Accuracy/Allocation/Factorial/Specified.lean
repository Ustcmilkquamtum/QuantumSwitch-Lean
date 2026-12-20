import Accuracy.Allocation.Factorial.Probability

/-! # Probability of every fixed set of erasures, with the other slots arbitrary -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Factorial

open Matrix QIT Score Physical Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {M N : ℕ}
    (C : Layout I T) (c : SwitchCircuit T M N) (Z : CMatrix (Pair I))
    (D : Fin N → MatrixMap T T) (ρ : CMatrix T.controlled) (S : Finset (Fin M)) {p : ℝ}

theorem forced_as_sum (p : ℝ) :
    forced C c Z D S p =
      ∑ U ∈ Sᶜ.powerset,
        evalA c D (filled (Comb.lift (idle C p)) (eraseMap C Z p) (S ∪ U)) := by
  let a := filled (Comb.lift (idle C p)) (eraseMap C Z p) S
  let b : Fin M → MatrixMap T T := fun _ => eraseMap C Z p
  have h₀ : chooseSlots Sᶜ a (a + b) =
      filled (allMap C Z p) (eraseMap C Z p) S := by
    have ha := erasure_sum C Z p 0
    simp only [add_zero,Complex.ofReal_zero,Complex.ofReal_one,zero_smul,one_smul] at ha
    funext i
    by_cases hi : i ∈ S <;> simp [a,b,filled,chooseSlots,hi,ha]
  have h₁ (U : Finset (Fin M)) : chooseSlots U a b =
      filled (Comb.lift (idle C p)) (eraseMap C Z p) (S ∪ U) := by
    funext i
    by_cases hi : i ∈ U <;> simp [a,b,filled,chooseSlots,hi]
  simpa only [h₀,h₁,one_pow,one_smul,forced] using
    (evalA_separate c D).expand a b 1 Sᶜ

theorem supersets_probability [Nonempty I]
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (hd : ∀ j, (D j).IsCompletelyPositive) (ht : ∀ j, (D j).IsTracePreserving)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) :
    ∑ U ∈ Sᶜ.powerset, probability C c Z D ρ p (S ∪ U) ≤ p^S.card := by
  have h := specified C c Z D S hp hp' hz hd ht ρ hρ h₁
  rw [forced_as_sum] at h
  simpa only [LinearMap.sum_apply,Matrix.trace_sum,Complex.re_sum,probability] using h

end QuantumSwitch.Accuracy.Allocation.Factorial
