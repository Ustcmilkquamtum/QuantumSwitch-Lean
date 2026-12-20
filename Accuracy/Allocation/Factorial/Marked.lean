import Accuracy.Allocation.Factorial.Probability

/-! # Summing the forced experiment over all possible selected calls -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Factorial

open Matrix QIT Score Physical Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {M N : ℕ}
    (C : Layout I T) (c : SwitchCircuit T M N) (Z : CMatrix (Pair I))
    (B : MatrixMap T T) (ρ : CMatrix T.controlled) {p : ℝ}

def special (B : MatrixMap T T) (j i : Fin N) :=
  if i = j then B else (Channel.idChannel T).map

def marked (p : ℝ) (S : Finset (Fin M)) :=
  ∑ j : Fin N, (forced C c Z (special (T := T) B j) S p ρ).trace.re

theorem marked_le [Nonempty I] (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (hb : B.IsCompletelyPositive) (ht : B.IsTracePreserving)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (S : Finset (Fin M)) :
    marked C c Z B ρ p S ≤ N * p^S.card := by
  refine (Finset.sum_le_sum (g := fun _ => p^S.card) fun j _ => ?_).trans_eq ?_
  · refine specified _ _ _ _ _ hp hp' hz ?_ ?_ ρ hρ h₁
    · intro i; unfold special; split
      · exact hb
      exact (Channel.idChannel T).completelyPositive
    intro i; unfold special; split
    · exact ht
    exact (Channel.idChannel T).tracePreserving
  simp

theorem marked_series (p : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (selected c (active C p Z 1 (Real.sqrt (1+t))) B ρ).trace.re =
      ∑ S ∈ (univ : Finset (Fin M)).powerset, t^S.card * marked C c Z B ρ p S := by
  rw [weighted_active _ _ _ ht,selected,LinearMap.sum_apply,Matrix.trace_sum,Complex.re_sum]
  simp only [marked,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact expansion_trace c (special (T := T) B j) ρ (allMap C Z p) (eraseMap C Z p) t

end QuantumSwitch.Accuracy.Allocation.Factorial
