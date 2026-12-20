import Paper.Lower.Flags.Probability

/-!
# Two distinct clean positions and the corresponding double replacement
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

variable {n : ℕ}

theorem move_two (η : ℝ) {p t : Fin n} (hpt : p ≠ t) (f : Finset (Fin n) → ℝ) :
    η^2 * (∑ s, prob η s * (if p ∉ s ∧ t ∉ s then f (insert t (insert p s)) else 0)) =
    (1-η)^2 * (∑ s, prob η s * (if p ∈ s ∧ t ∈ s then f s else 0)) := by
  have h := move_one η p (fun s => if t ∉ s then f (insert t s) else 0)
  have h' := move_one η t (fun s => if p ∈ s then f s else 0)
  simp only [Finset.mem_insert, hpt.symm, false_or] at h
  simp only [Finset.mem_insert,hpt,false_or] at h'
  have he (s : Finset (Fin n)) : (if p ∈ s then (if t ∉ s then f (insert t s) else 0) else 0) =
      (if t ∉ s then (if p ∈ s then f (insert t s) else 0) else 0) := by
    split_ifs <;> rfl
  simp only [he] at h
  rw [sq,sq,mul_assoc, mul_assoc (1-η)]
  simp only [ite_and,show ∀ s : Finset (Fin n), p ∈ s ∧ t ∈ s ↔ t ∈ s ∧ p ∈ s from
    fun _ => and_comm]
  rw [h,mul_left_comm,h']

theorem average_sum (η : ℝ) (A B : Finset (Fin n))
    (f : Fin n → Fin n → Finset (Fin n) → ℝ) :
    ∑ s, prob η s * (∑ p ∈ A, ∑ t ∈ B, f p t s) =
      ∑ p ∈ A, ∑ t ∈ B, ∑ s, prob η s * f p t s := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem restrict_pairs (A B : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P]
    (f : Fin n → Fin n → ℝ) :
    ∑ p ∈ A.filter P, ∑ t ∈ B.filter P, f p t =
      ∑ p ∈ A, ∑ t ∈ B, if P p ∧ P t then f p t else 0 := by
  simp only [Finset.sum_filter,ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero]

theorem move_pairs (η : ℝ) (A B : Finset (Fin n)) (hd : Disjoint A B)
    (f : Fin n → Fin n → Finset (Fin n) → ℝ) :
    η^2 * (∑ s, prob η s *
      (∑ p ∈ A \ s, ∑ t ∈ B \ s, f p t (insert t (insert p s)))) =
    (1-η)^2 * (∑ s, prob η s * (∑ p ∈ A ∩ s, ∑ t ∈ B ∩ s, f p t s)) := by
  have h₁ (C s : Finset (Fin n)) : C \ s = C.filter (· ∉ s) := by ext; simp
  have h₂ (C s : Finset (Fin n)) : C ∩ s = C.filter (· ∈ s) := by ext; simp
  simp only [h₁,h₂,restrict_pairs]
  rw [average_sum η A B (fun p t s =>
        if p ∉ s ∧ t ∉ s then f p t (insert t (insert p s)) else 0),
      average_sum η A B (fun p t s => if p ∈ s ∧ t ∈ s then f p t s else 0)]
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => move_two η ?_ (f p t)
  exact fun h => Finset.disjoint_left.mp hd hp (h.symm ▸ ht)

end

end QuantumSwitch.Paper.Lower.Flags
