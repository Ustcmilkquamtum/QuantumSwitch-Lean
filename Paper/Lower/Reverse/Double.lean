import Paper.Lower.Reverse.Residual

/-!
# Summing over both lists of Bell halves before and after first-success conditioning
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} (A B : Finset (Fin n))

section

variable {T G : Type} [Fintype T] [DecidableEq T] [Nonempty T] [Fintype G]

theorem sum_R (v : Wave n T G) :
    ∑ t ∈ B, weight (R t v) ≤ 66 * weight v + 2 * B.card * weight (tail B v) :=
  list_collective _ _ (by simp [half,target]) _

theorem sum_Q {t : Fin n} (ht : t ∉ A) (v : Wave n T G) :
    ∑ p ∈ A, weight (Q p t (R t v)) ≤
      66 * weight (R t v) + 2 * A.card * weight (tail A v) := by
  refine (list_collective A (stored t) (by simp [half,stored]) (R t v)).trans ?_
  rw [tail_R A ht]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((R_proj _).bound _) (by positivity))

theorem sum_QR (hd : Disjoint A B) (v : Wave n T G) :
    ∑ p ∈ A, ∑ t ∈ B, weight (Q p t (R t v)) ≤
      4356 * weight v + 132 * ((B.card : ℝ) * weight (tail B v)) +
       2 * (((A.card : ℝ) * B.card) * weight (tail A v)) := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun t ht => sum_Q A (Finset.disjoint_left.mp hd.symm ht) v)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  linarith only [sum_R B v]

end

variable {T X L : Register} [Nonempty T] {c : Comb T X (L.tensor T) n}
  {b : Base T (T × T) n} {v : Output c}

theorem selected_QR (hd : Disjoint A B)
    (ha : A.card ≤ Fintype.card T ^ 2) (hb : B.card ≤ Fintype.card T ^ 2)
    (he : ∀ i ∈ A ∪ B, b.family i = replaced T) (hv : v ∈ slice c (b.before 0)) :
    ∑ j ∈ A, ∑ p ∈ A, ∑ t ∈ B, weight (Q p t (R t (first A P v j))) ≤
      4490 * weight v := by
  have hd₁ : 1 ≤ (Fintype.card T : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := T)
  have ha' : (A.card : ℝ) ≤ (Fintype.card T : ℝ)^2 := by exact_mod_cast ha
  have hb' : (B.card : ℝ) ≤ (Fintype.card T : ℝ)^2 := by exact_mod_cast hb
  have hb₄ : (B.card : ℝ) ≤ (Fintype.card T : ℝ)^4 :=
    hb'.trans (pow_le_pow_right₀ hd₁ (by decide))
  have hab₄ : (A.card : ℝ) * B.card ≤ (Fintype.card T : ℝ)^4 := by
    refine (mul_le_mul ha' hb' (by positivity) (by positivity)).trans_eq ?_
    ring
  have h₁ := tail_selected A B hb (fun i h => he i (Finset.mem_union_right _ h)) hv hb₄
  have h₂ := tail_selected A A ha (fun i h => he i (Finset.mem_union_left _ h)) hv hab₄
  refine (Finset.sum_le_sum (fun j _ => sum_QR A B hd (first A P v j))).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [h₁, h₂, first_sum A P P_proj v]

end

end QuantumSwitch.Paper.Lower.Reverse
