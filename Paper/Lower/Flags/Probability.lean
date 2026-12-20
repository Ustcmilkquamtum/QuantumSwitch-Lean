import Paper.Lower.Pattern

/-!
# Bernoulli replacement masks and exact single-position reweighting
-/

namespace QuantumSwitch.Paper.Lower.Flags

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Pattern
open QuantumSwitch.Haar (bvalue)
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} {η : ℝ}

def prob (η : ℝ) (s : Finset (Fin n)) : ℝ := η^s.card * (1-η)^(n-s.card)

theorem prob_nonneg (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (s : Finset (Fin n)) :
    0 ≤ prob η s :=
  mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _)

theorem prob_sum (η : ℝ) (n : ℕ) : ∑ s : Finset (Fin n), prob η s = 1 := by
  have h := Fintype.prod_add (fun _ : Fin n => η) (fun _ => 1-η)
  simpa [prob,Finset.card_compl] using h.symm

theorem prob_insert (η : ℝ) {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) :
    η * prob η s = (1-η) * prob η (insert i s) := by
  have h := Finset.card_le_univ (insert i s)
  rw [Finset.card_insert_of_notMem hi,Fintype.card_fin] at h
  rw [prob,prob,Finset.card_insert_of_notMem hi,
    show n - s.card = n - (s.card+1) + 1 by omega,pow_succ,pow_succ]
  ring

theorem move_one (η : ℝ) (i : Fin n) (f : Finset (Fin n) → ℝ) :
    η * (∑ s, prob η s * (if i ∉ s then f (insert i s) else 0)) =
      (1-η) * (∑ s, prob η s * (if i ∈ s then f s else 0)) := by
  simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_bij (fun s _ => insert i s)
    (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_insert_self _ _⟩)
    ?_ ?_ ?_
  · intro s hs t ht h
    have hh := congrArg (fun w : Finset (Fin n) => w.erase i) h
    simpa only [Finset.erase_insert (Finset.mem_filter.mp hs).2,
      Finset.erase_insert (Finset.mem_filter.mp ht).2] using hh
  · intro t ht
    exact ⟨t.erase i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.notMem_erase _ _⟩,
      Finset.insert_erase (Finset.mem_filter.mp ht).2⟩
  · intro s hs
    rw [← mul_assoc,prob_insert η (Finset.mem_filter.mp hs).2,mul_assoc]

theorem marginal (η : ℝ) (i : Fin n) :
    ∑ s, prob η s * (if i ∈ s then 1 else 0) = η := by
  have h := move_one η i (fun _ => 1)
  have h' : (∑ s, prob η s * (if i ∉ s then 1 else 0)) +
      (∑ s, prob η s * (if i ∈ s then 1 else 0)) = 1 := by
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← prob_sum η n]
    exact Finset.sum_congr rfl fun s _ => by by_cases hi : i ∈ s <;> simp [hi]
  linarith only [h,congrArg (η * ·) h']

theorem mean_card (η : ℝ) (A : Finset (Fin n)) :
    ∑ s, prob η s * ((A ∩ s).card : ℝ) = η * A.card := by
  have he (s : Finset (Fin n)) :
      ((A ∩ s).card : ℝ) = ∑ i ∈ A, if i ∈ s then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter,show A.filter (· ∈ s) = A ∩ s by ext; simp]
    simp
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [marginal,Finset.sum_const,nsmul_eq_mul]
  exact mul_comm _ _

end

end QuantumSwitch.Paper.Lower.Flags
