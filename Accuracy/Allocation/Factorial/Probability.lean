import Accuracy.Allocation.Factorial.Forced

/-!
# The actual distribution over erasure labels

A test that preserves the erasure pattern can decrease the mass of each
pattern separately. The factorial and quadratic estimates therefore apply
to subnormalized tests as well.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Factorial

open Matrix QIT Score Physical Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {M N : ℕ}
    (C : Layout I T) (c : SwitchCircuit T M N) (Z : CMatrix (Pair I))
    (D : Fin N → MatrixMap T T) (ρ : CMatrix T.controlled) {p : ℝ}

theorem expansion_trace (A E : MatrixMap T T) (t : ℝ) :
    (evalA c D (fun _ => A + (t:ℂ) • E) ρ).trace.re =
      ∑ S ∈ (univ : Finset (Fin M)).powerset,
        t^S.card * (evalA c D (filled A E S) ρ).trace.re := by
  rw [forced_expansion]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Matrix.trace_sum,
    Matrix.trace_smul,smul_eq_mul,Complex.re_sum,← Complex.ofReal_pow,Complex.re_ofReal_mul]

/-- A slot in S emits an erasure, and every other first-label slot is idle. -/
def probability (p : ℝ) (S : Finset (Fin M)) :=
  (evalA c D (filled (Comb.lift (idle C p)) (eraseMap C Z p) S) ρ).trace.re

theorem probability_nonneg (p : ℝ) (hd : ∀ j, (D j).IsCompletelyPositive)
    (hρ : ρ.PosSemidef) (S : Finset (Fin M)) :
    0 ≤ probability C c Z D ρ p S := by
  have he : (evalA c D (filled (Comb.lift (idle C p)) (eraseMap C Z p) S)).IsCompletelyPositive := by
    refine c.run_cp _ ?_
    rintro (j|j)
    · simp only [Sum.elim_inl,filled,chooseSlots]
      split <;> exact MatrixMap.ofKraus_completelyPositive _
    exact hd j
  exact (MatrixMap.isCompletelyPositive_mapsPositive _ he _ hρ).trace_nonneg.1

theorem erasure_sum (p : ℝ) (t : ℝ) :
    Comb.lift (idle C p) + ((1+t:ℝ):ℂ) • eraseMap C Z p =
      allMap C Z p + (t:ℂ) • eraseMap C Z p := by
  have h : allMap C Z p = Comb.lift (idle C p) + eraseMap C Z p := by
    apply LinearMap.ext
    intro X
    simp only [allMap,eraseMap,LinearMap.add_apply,Comb.lift_apply,MatrixMap.ofKraus,
      LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_option,kraus]
  rw [h,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,add_assoc]

theorem generating_function (p t : ℝ) :
    ∑ S : Finset (Fin M), (1+t)^S.card * probability C c Z D ρ p S =
      ∑ S ∈ (univ : Finset (Fin M)).powerset, t^S.card * (forced C c Z D S p ρ).trace.re := by
  have he : (univ : Finset (Fin M)).powerset = univ := by ext; simp
  unfold probability forced
  conv_lhs => rw [← he]
  rw [← expansion_trace,← expansion_trace,erasure_sum]

variable [Nonempty I]

theorem normalized (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (ht : ∀ j, (D j).IsTracePreserving) (h₁ : ρ.trace = 1) :
    ∑ S, probability C c Z D ρ p S = 1 := by
  have he : (univ : Finset (Fin M)).powerset = univ := by ext; simp
  have hx := expansion_trace c D ρ (Comb.lift (idle C p)) (eraseMap C Z p) 1
  have ha := erasure_sum C Z p 0
  simp only [add_zero,Complex.ofReal_zero,zero_smul] at ha
  simp only [he,one_pow,one_mul,ha] at hx
  refine hx.symm.trans ?_
  have ht' : (evalA c D (fun _ => allMap C Z p)).IsTracePreserving := by
    refine c.run_tp _ ?_
    rintro (j|j)
    · exact all_tp C Z hp hp' hz
    exact ht j
  rw [ht' ρ,h₁,Complex.one_re]

theorem erasure_factorial (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (hd : ∀ j, (D j).IsCompletelyPositive) (ht : ∀ j, (D j).IsTracePreserving)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) (l : ℕ) :
    ∑ S : Finset (Fin M), (S.card.choose l:ℝ) * probability C c Z D ρ p S ≤ (M.choose l:ℝ) * p^l := by
  simpa only [one_mul] using factorial_bound
    (m := Finset.card) (f := probability C c Z D ρ p) (b := 1) (p := p)
    (fun t _ => generating_function C c Z D ρ p t)
    (fun S => (specified C c Z D S hp hp' hz hd ht ρ hρ h₁).trans_eq (one_mul _).symm) l

theorem erasure_square (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2)
    (hd : ∀ j, (D j).IsCompletelyPositive) (ht : ∀ j, (D j).IsTracePreserving)
    (hρ : ρ.PosSemidef) (h₁ : ρ.trace = 1) {n : ℝ} (hn : 1 ≤ n) (hm : M*p ≤ n)
    (f : Finset (Fin M) → ℝ) (hf : ∀ S, f S ≤ probability C c Z D ρ p S) :
    ∑ S : Finset (Fin M), (1 + (S.card:ℝ)/n)^2 * f S ≤ 5 := by
  refine le_trans (Finset.sum_le_sum fun S _ =>
    mul_le_mul_of_nonneg_left (hf S) (sq_nonneg _)) ?_
  rw [← mul_one (5:ℝ)]
  exact square_bound (m := Finset.card) (by norm_num) hp hn hm
    (fun l => by simpa only [one_mul] using erasure_factorial C c Z D ρ hp hp' hz hd ht hρ h₁ l)

end QuantumSwitch.Accuracy.Allocation.Factorial
