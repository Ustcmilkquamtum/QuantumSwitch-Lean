import Accuracy.Lower.Past.Spill
import Accuracy.Lower.Past.Initial
import Paper.Lower.Reverse.Branches

/-!
# Splitting first and repeated returns to the reference test
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse (Wave first split_first repeat_sum QR)

variable {k n : ℕ} {G : Type} [Fintype G] (A B : Positions n) (v : Wave n (Fin k) G)

def repeatTerm : ℝ := ((A.card:ℝ)/(k:ℝ)^2) *
   ∑ j ∈ A, ∑ s ∈ A, ∑ t ∈ B, weight (Reverse.Q s t (Reverse.R t (first A Reverse.P v j)))

def tests : ℝ :=
  ∑ s ∈ A, ∑ t ∈ B, if t < s then weight (Reverse.R t (Reverse.Q s t (Reverse.P s v))) else 0

theorem single_split {s t : Fin n} (ht : t ∉ A) (hst : t < s) :
    weight (Reverse.R t (Reverse.Q s t (Reverse.P s v))) ≤
      2 * (weight (Reverse.Q s t (Reverse.R t (first A Reverse.P v s))) +
        ((A.card:ℝ)/(k:ℝ)^2) * ∑ j ∈ A,
          weight (Reverse.Q s t (Reverse.R t (first A Reverse.P v j)))) := by
  rw [← QR hst.ne',split_first A Reverse.P v s,map_add,map_add,map_sum,map_sum]
  have hh := repeat_sum A v ht hst
  rw [Fintype.card_fin,inv_pow,← div_eq_mul_inv] at hh
  exact (weight_add_le _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by norm_num))

theorem split_tests (hd : Disjoint A B) :
    tests A B v ≤ 2 * (firstTerm A B v + repeatTerm A B v) := by
  let D := (A.card:ℝ)/(k:ℝ)^2
  let H (s t j : Fin n) := weight (Reverse.Q s t (Reverse.R t (first A Reverse.P v j)))
  have ht (s : Fin n) (t : Fin n) (ht : t ∈ B) :
      (if t < s then weight (Reverse.R t (Reverse.Q s t (Reverse.P s v))) else 0) ≤
      2 * ((if t < s then H s t s else 0) + D * ∑ j ∈ A, H s t j) := by
    by_cases h : t < s
    · rw [ite_eq_left h,ite_eq_left h]
      exact single_split A v (Finset.disjoint_left.mp hd.symm ht) h
    rw [ite_eq_right h,ite_eq_right h,zero_add]
    exact mul_nonneg (by norm_num) (mul_nonneg (by unfold D; positivity)
      (Finset.sum_nonneg fun _ _ => weight_nonneg _))
  have he := Finset.sum_le_sum (s := A) fun s _ =>
    Finset.sum_le_sum (s := B) fun t h => ht s t h
  refine he.trans_eq ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_filter]
  have hh : (∑ s ∈ A, ∑ t ∈ B, ∑ j ∈ A, H s t j) = ∑ j ∈ A, ∑ s ∈ A, ∑ t ∈ B, H s t j := by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hh]
  rfl

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
