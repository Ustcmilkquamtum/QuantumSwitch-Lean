import Accuracy.Optimal.Moderate.Change

/-!
# Extending a time-restricted sum under a positive test

The later terms are orthogonal to the earlier vector even after
pulling back both copies of the first Bell test.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate
open QIT Matrix Young Shared Equiv Lower Lower.Frame Paper.Lower.Reverse
open scoped Kronecker ComplexConjugate Matrix.Norms.L2Operator

open Function

variable {k n : ℕ} {M : Machine k n} {C : Protocol k n} {E : Ensemble M C}
variable {A B : Type} {s t : Fin n} {m r : ℕ}

def prior (J : Finset (Fin n)) (t : Fin n) := J.filter (· < t)

@[simp] theorem mem_prior {J : Finset (Fin n)} {t s : Fin n} :
    s ∈ prior J t ↔ s ∈ J ∧ s < t := Finset.mem_filter

theorem prior_prior {J : Finset (Fin n)} (h : s < t) :
    prior (prior J t) s = prior J s := by
  ext r
  simp only [mem_prior]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans h⟩,a.2⟩⟩

namespace Trial

variable [NeZero k] (T : Trial M)
open Flow

theorem extend {J : Finset (Fin n)} {U : Fin n → Flow M C} (ht : t ∉ J)
    (h : ∀ s ∈ J, T.pulse s (U s)) :
    T.score (T.head t (∑ s ∈ prior J t, U s)) ≤ T.score (T.head t (∑ s ∈ J, U s)) := by
  let K := J.filter (¬ · < t)
  have he : ∑ s ∈ J, U s = (∑ s ∈ prior J t, U s) + ∑ s ∈ K, U s :=
    (Finset.sum_filter_add_sum_filter_not J (· < t) U).symm
  rw [he,map_add]
  refine extend_mass ?_
  unfold head
  rw [firstBell_adj,Finset.sum_apply,overlap_sum_right]
  refine Finset.sum_eq_zero fun r hr => ?_
  obtain ⟨hr,htr⟩ := Finset.mem_filter.mp hr
  have htr' : t < r := lt_of_le_of_ne (le_of_not_gt htr) (by rintro rfl; exact ht hr)
  have hL := T.head_local (t := t) (C := C) (m := r.val) htr'
  refine (h r hr).vanishes (hL.keeps le_rfl (hL.keeps le_rfl ?_))
  refine T.sum_cut _ fun s hs => ?_
  exact (h _ (mem_prior.mp hs).1).early ((mem_prior.mp hs).2.trans htr')

theorem sum_bound {J : Finset (Fin n)} {U : Fin n → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ s ∈ J, U s ≤ a) : ∑ s ∈ J, U s ≤ n * a := by
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using J.card_le_univ)) ha

omit [NeZero k] in
theorem pair_sum_bound {U : Pair k → ℝ} {a : ℝ}
    (h : ∀ q, U q ≤ a) : ∑ q, U q ≤ (k : ℝ)^2 * a := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun q _ => h q).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,sq]

theorem risk_sum {J : Finset (Fin n)} {U : Fin n → Flow M C} {a : ℝ} {d : Bit}
    (ha : 0 ≤ a) (h : ∀ s ∈ J, T.risk d (U s) a) :
    T.risk d (∑ s ∈ J, U s) (n^2 * a) :=
  Cost.finite _ ha h (Nat.cast_le.mpr (show J.card ≤ n from by simpa using J.card_le_univ))

theorem risk_pairs {U : Pair k → Flow M C} {a : ℝ} {d : Bit}
    (ha : 0 ≤ a) (h : ∀ q, T.risk d (U q) a) :
    T.risk d (∑ q, U q) (k^4 * a) := by
  rw [show (k : ℝ)^4 = ((k : ℝ)^2)^2 by ring]
  exact Cost.finite _ ha (fun q _ => h q) (by simp [sq])

end Trial

end QuantumSwitch.Accuracy.Optimal.Moderate
