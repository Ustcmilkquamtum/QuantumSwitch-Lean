import Accuracy.Allocation.Factorial.Erasure
import Accuracy.Allocation.Factorial.Expand

/-! # Forcing arbitrary named erasures in an adaptive circuit -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Factorial

open Matrix QIT Score Physical Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {M N : ℕ}
    (C : Layout I T) (c : SwitchCircuit T M N) (Z : CMatrix (Pair I))
    (D : Fin N → MatrixMap T T) (S : Finset (Fin M)) {p : ℝ}

def evalA (c : SwitchCircuit T M N) (D : Fin N → MatrixMap T T)
    (a : Fin M → MatrixMap T T) := c.run (Sum.elim a D)

theorem evalA_separate : Separate (evalA c D) := by
  intro a i x y z
  have he (u : MatrixMap T T) :
      Function.update (Sum.elim a D) (.inl i) u = Sum.elim (Function.update a i u) D := by
    funext j
    rcases j with j|j
    · by_cases h : j = i <;> simp [h]
    · simp
  simpa only [he,evalA] using c.run_update_add_smul (.inl i) (Finset.mem_univ _)
    (Sum.elim a D) x y z

def filled (A E : MatrixMap T T) (S : Finset (Fin M)) :=
  chooseSlots S (fun _ => A) (fun _ => E)

theorem filled_scale (A E : MatrixMap T T) (z : ℂ) :
    evalA c D (filled A (z • E) S) = z^S.card • evalA c D (filled A E S) := by
  have he : filled A (z • E) S =
      chooseSlots S (filled A E S) (z • filled A E S) := by
    funext i
    by_cases hi : i ∈ S <;> simp [filled,chooseSlots,hi]
  rw [he]
  exact (evalA_separate c D).scale_subset _ _ _

theorem forced_expansion (A E : MatrixMap T T) (z : ℂ) :
    evalA c D (fun _ => A + z • E) =
      ∑ S ∈ (univ : Finset (Fin M)).powerset, z^S.card • evalA c D (filled A E S) :=
  (evalA_separate c D).expand_all (fun _ => A) (fun _ => E) z

/-- All histories use the erasure operation at the names in S. The
order in which these names occur may depend on classical outcomes. -/
def forced (p : ℝ) :=
  evalA c D (filled (allMap C Z p) (eraseMap C Z p) S)

/-- Complete the forced erasures at unit strength by an idle operation
on the complementary subspace. -/
def full (p : ℝ) :=
  evalA c D (filled (allMap C Z p) (allMap C Z 1) S)

theorem forced_cp (p : ℝ) (hd : ∀ j, (D j).IsCompletelyPositive) :
    (forced C c Z D S p).IsCompletelyPositive := by
  refine c.run_cp _ ?_
  rintro (j|j)
  · simp only [Sum.elim_inl,filled,chooseSlots]
    split <;> exact MatrixMap.ofKraus_completelyPositive _
  exact hd j

theorem forced_scaled (hp : 0 ≤ p) :
    forced C c Z D S p = (p:ℂ)^S.card •
      evalA c D (filled (allMap C Z p) (eraseMap C Z 1) S) := by
  rw [forced,erase_scaled C Z hp,filled_scale]

theorem full_domination (p : ℝ) (hd : ∀ j, (D j).IsCompletelyPositive) :
    (full C c Z D S p - evalA c D (filled (allMap C Z p) (eraseMap C Z 1) S)).IsCompletelyPositive := by
  unfold full evalA
  refine run_difference _ _ _ ?_ ?_ ?_
  · rintro (j|j)
    · simp only [Sum.elim_inl,filled,chooseSlots]
      split <;> exact MatrixMap.ofKraus_completelyPositive _
    exact hd j
  · rintro (j|j)
    · simp only [Sum.elim_inl,filled,chooseSlots]
      split <;> exact MatrixMap.ofKraus_completelyPositive _
    exact hd j
  · rintro (j|j)
    · simp only [Sum.elim_inl,filled,chooseSlots]
      split
      · exact erase_sub C Z 1
      exact cp_same (X := T) (Y := T) _
    exact cp_same (X := T) (Y := T) _

variable [Nonempty I]

theorem full_tp (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (ht : ∀ j, (D j).IsTracePreserving) :
    (full C c Z D S p).IsTracePreserving := by
  refine c.run_tp _ ?_
  rintro (j|j)
  · simp only [Sum.elim_inl,filled,chooseSlots]
    split
    · exact all_tp C Z (by norm_num) le_rfl hz
    exact all_tp C Z hp hp' hz
  exact ht j

theorem specified (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (hd : ∀ j, (D j).IsCompletelyPositive) (ht : ∀ j, (D j).IsTracePreserving)
    (ρ : CMatrix T.controlled) (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) :
    (forced C c Z D S p ρ).trace.re ≤ p^S.card := by
  have he := (MatrixMap.isCompletelyPositive_mapsPositive _
    (full_domination C c Z D S p hd) ρ hρ).trace_nonneg.1
  rw [LinearMap.sub_apply,Matrix.trace_sub,full_tp C c Z D S hp hp' hz ht ρ,
    h₁,Complex.sub_re,Complex.one_re,Complex.zero_re,sub_nonneg] at he
  rw [forced_scaled C c Z D S hp,LinearMap.smul_apply,Matrix.trace_smul,
    smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  exact mul_le_of_le_one_right (by positivity) he

end QuantumSwitch.Accuracy.Allocation.Factorial
