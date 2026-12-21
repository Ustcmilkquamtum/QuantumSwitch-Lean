import Accuracy.Optimal.Moderate.Trial

/-! # The derivative as the last physical change -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

namespace Trial

variable [NeZero k] (T : Trial M)
open Flow

variable {F G : Flow M C} {U : Pair k → Flow M C}

namespace Change

variable {T}

theorem pulse (h : T.Change s F U) (l : Pair k) : T.pulse s (U l) :=
  Pulse.changed (h.step l) (h.zero l) (fun t ht => h.early t ht l)

theorem test_pulse (h : T.Change s F U) {L : Pair k → Module.End ℂ (Flow M C)}
    (hl : ∀ q, Local s.val (L q)) (q : Pair k) : T.pulse s (L q (U q)) := by
  refine Pulse.changed ((hl q).keeps le_rfl (h.step q)) (h.zero q) ?_
  intro t ht
  exact (hl q).keeps (show s.val ≤ t.val from ht.le) (h.early t ht q)

theorem test_row (h : T.Change s F U) {L : Pair k → Module.End ℂ (Flow M C)}
    (hl : ∀ q, Local s.val (L q)) :
    T.score (∑ q, L q (U q)) ≤ T.p / k * ∑ q, T.score (L q F) := by
  unfold score magnitude
  rw [Finset.sum_apply]
  exact Matched.row (U := fun q => L q (U q)) (V := fun q => L q F)
    (fun q => (hl q).keeps le_rfl (h.step q)) h.row s.isLt.le le_rfl

theorem single (h : T.Change s F U) (q : Pair k) :
    T.score (U q) ≤ T.p / k * T.score F := by
  let X (V : Pair k → Flow M C) (l : Pair k) := if l = q then V l else 0
  have he (l : Pair k) : Matched T.D T.b s (h.oracle l) (X U l) (X (fun _ => F) l) := by
    unfold X
    split
    · exact h.step l
    · exact Matched.zero
  have hx := Matched.row he h.row s.isLt.le le_rfl
  simpa [X,ite_apply,apply_ite weight,score,magnitude,finish] using hx

theorem mass (h : T.Change s F U) (hF : T.Source F) :
    ∑ q, T.score (U q) ≤ T.p * k := by
  refine (Finset.sum_le_sum fun q _ => h.single q).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,← mul_assoc]
  have he : (k : ℝ) * k * (T.p / k) = T.p * k := by
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
    field_simp
  rw [he]
  exact mul_le_of_le_one_right (mul_nonneg T.hp (by positivity)) hF.mass

end Change

theorem sum_cut {L : Type} (J : Finset L) {W : L → Flow M C} (h : ∀ j ∈ J, T.earlier t (W j)) :
    T.earlier t (∑ j ∈ J, W j) := Matched.sum J h

theorem score_sum (J : Finset (Fin n)) {W : Fin n → Flow M C}
    (h : ∀ s ∈ J, T.pulse s (W s)) :
    T.score (∑ s ∈ J, W s) = ∑ s ∈ J, T.score (W s) := Pulse.total J h

theorem score_cap {J : Finset (Fin n)} {W : Fin n → Flow M C} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ s ∈ J, T.pulse s (W s)) (hb : ∀ s ∈ J, T.score (W s) ≤ a) :
    T.score (∑ s ∈ J, W s) ≤ n * a := by
  rw [T.score_sum J h]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using J.card_le_univ)) ha

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
