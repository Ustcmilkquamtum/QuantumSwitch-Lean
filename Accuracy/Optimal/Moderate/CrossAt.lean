import Accuracy.Optimal.Moderate.CenterCost
import Accuracy.Optimal.Moderate.ArraySum

/-! # From the centered form to the surviving positive score -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Young.Bell Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

variable {k n a b g h : ℕ} {G : Type} [Fintype G] {s t : Fin n}
  {I J X Y : Finset (Fin n)}

def crossAt (F : Fin n → Fin n → Prop) [DecidableRel F] (I J : Finset (Fin n))
    (u v : Wave n (Fin k) G) :=
  ∑ s ∈ J, ∑ t ∈ I, if F t s then overlap u (centeredTest t s v) else 0

def sumCorrection (I J : Finset (Fin n)) (u : Wave n (Fin k) G) :=
  ∑ s ∈ J, ∑ t ∈ I, correction t s u

def sumDouble (I J : Finset (Fin n)) (u : Wave n (Fin k) G) :=
  ∑ _s ∈ J, ∑ t ∈ I, weight (top t u)

theorem center_to_positive (F : Fin n → Fin n → Prop) [DecidableRel F]
    (hd : Disjoint I J) (u v : Wave n (Fin k) G) :
    pairPortion F I J u ≤
      2 * (crossAt F I J u v).re + rectangle I J (u-v) +
      debit k * (sumCorrection I J u + sumCorrection I J v) +
      (debit k)^2 * sumDouble I J (u-v) := by
  rw [pairPortion_subscore]
  simp only [subscore,Finset.sum_filter,crossAt,Complex.re_sum,sumDouble,
    sumCorrection,rectangle,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
  split
  · exact centered_entry (s := s) (t := t) (fun he => Finset.disjoint_left.mp hd ht (he ▸ hs)) u v
  · simp only [Complex.zero_re,mul_zero,zero_add]
    have ha := debit_nonneg k
    have hn (w : Wave n (Fin k) G) : 0 ≤ correction t s w :=
      add_nonneg (weight_nonneg _) (weight_nonneg _)
    exact add_nonneg (add_nonneg (weight_nonneg _) (mul_nonneg ha (add_nonneg (hn u) (hn v))))
      (mul_nonneg (sq_nonneg _) (weight_nonneg _))

def reversed (X Y : Finset (Fin n)) (t s : Fin n) := t ∈ X ∧ s ∈ Y ∧ s < t

instance (X Y : Finset (Fin n)) : DecidableRel (reversed X Y) :=
  fun _ _ => by unfold reversed; infer_instance

theorem cross_reversed (X Y I J : Finset (Fin n)) (u v : Wave n (Fin k) G) :
    crossAt (reversed X Y) I J u v =
      ∑ t ∈ X, ∑ s ∈ Y with s < t,
        if t ∈ I ∧ s ∈ J then overlap u (centeredTest t s v) else 0 := by
  rw [crossAt,Finset.sum_comm]
  have hh (t : Fin n) :
      ∑ s ∈ J, (if reversed X Y t s then overlap u (centeredTest t s v) else 0) =
      if t ∈ X then ∑ s ∈ Y with s < t,
        if s ∈ J then overlap u (centeredTest t s v) else 0 else 0 := by
    by_cases ht : t ∈ X
    · simp only [reversed,ht,true_and,ite_true,← Finset.sum_filter]
      congr 1
      ext
      simp [and_comm]
    · simp [reversed,ht]
  have hg (t : Fin n) :
      (∑ s ∈ Y with s < t, if t ∈ I ∧ s ∈ J then overlap u (centeredTest t s v) else 0) =
      if t ∈ I then ∑ s ∈ Y with s < t,
        if s ∈ J then overlap u (centeredTest t s v) else 0 else 0 := by
    by_cases ht : t ∈ I <;> simp [ht]
  simp only [hh,hg,← Finset.sum_filter,Finset.filter_mem_eq_inter]
  rw [Finset.inter_comm]


end QuantumSwitch.Accuracy.Optimal.Moderate
