import Accuracy.Lower.Past.Rows

/-!
# High-row remainders in the repeated terms
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse

variable {n : ℕ} {D G : Type} [Fintype D] [DecidableEq D]

def spill (I : Finset (Fin n)) : Module.End ℂ (Wave n D G) :=
  (ports (listed I)).act (above D I.card)

theorem spill_P (I : Finset (Fin n)) (p : Fin n) (v : Wave n D G) :
    spill I (Reverse.P p v) = Reverse.P p (spill I v) :=
  ports_link (listed I) (by simp [listed,half,ref]) (by simp [listed,half,stored]) _ _

theorem spill_R (I : Finset (Fin n)) {t : Fin n} (ht : t ∉ I) (v : Wave n D G) :
    spill I (Reverse.R t v) = Reverse.R t (spill I v) := by
  refine ports_link (listed I) ?_ (by simp [listed,half,target]) _ _
  intro i
  have hne : I.orderEmbOfFin rfl i ≠ t := fun h => ht (h ▸ listed_mem I i)
  simpa [listed, half] using hne

variable [Fintype G] [Nonempty D]

theorem collect_bound (I : Finset (Fin n)) (z : Site n)
    (hz : ∀ p ∈ I, half p ≠ z) (v : Wave n D G) :
    ∑ p ∈ I, weight (link (half p) z v) ≤
      514 * weight v + 2 * (I.card : ℝ) * weight (spill I v) := by
  have h : ∀ i, listed I i ≠ z := fun i => hz _ (listed_mem I i)
  rw [← listed_sum]
  refine le_trans ?_ (cutoff_sum (listed I) h v)
  exact le_of_eq (Finset.sum_congr rfl fun i _ => congrArg weight (link_symm (h i) v))


variable (A B : Finset (Fin n))

theorem clip_R (v : Wave n D G) :
    ∑ t ∈ B, weight (Reverse.R t v) ≤ 514 * weight v + 2 * B.card * weight (spill B v) :=
  collect_bound _ _ (by simp [half,target]) _

theorem clip_Q {t : Fin n} (ht : t ∉ A) (v : Wave n D G) :
    ∑ p ∈ A, weight (Reverse.Q p t (Reverse.R t v)) ≤
      514 * weight (Reverse.R t v) + 2 * A.card * weight (spill A v) := by
  refine (collect_bound A (stored t) (by simp [half,stored]) (Reverse.R t v)).trans ?_
  rw [spill_R A ht]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((R_proj _).bound _) (by positivity))

theorem clip_QR (hd : Disjoint A B) (v : Wave n D G) :
    ∑ p ∈ A, ∑ t ∈ B, weight (Reverse.Q p t (Reverse.R t v)) ≤
      264196 * weight v + 1028 * ((B.card : ℝ) * weight (spill B v)) +
       2 * (((A.card : ℝ) * B.card) * weight (spill A v)) := by
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun t ht => clip_Q A (Finset.disjoint_left.mp hd.symm ht) v)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  linarith only [clip_R B v]


theorem repeated_sum (hd : Disjoint A B) (v : Wave n D G) :
    (∑ j ∈ A, ∑ p ∈ A, ∑ t ∈ B, weight (Reverse.Q p t (Reverse.R t (first A Reverse.P v j)))) ≤
      264196 * weight v + 1028 * ((B.card : ℝ) * weight (spill B v)) +
       2 * (((A.card : ℝ) * B.card) * weight (spill A v)) := by
  refine (Finset.sum_le_sum (fun j _ => clip_QR A B hd (first A Reverse.P v j))).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (first_sum A Reverse.P P_proj v) (by norm_num))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (first_linear_sum A Reverse.P P_proj (spill B) (fun i _ => spill_P _ i) v) (by positivity))
      (by norm_num))) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (first_linear_sum A Reverse.P P_proj (spill A) (fun i _ => spill_P _ i) v) (by positivity))
      (by norm_num))

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
