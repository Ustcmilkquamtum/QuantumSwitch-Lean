import Accuracy.Lower.Frame.Spectator

/-!
# Extending a prefix before applying a positive test

A test at time t can see its own record but no later one. Consequently
earlier and strictly later last-change terms remain orthogonal after
the test. If t belongs to the summation set, its own term is removed
before extending the prefix.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function

variable {T X Y : Register} {E R S : Type} [Fintype E] [Fintype R] [Fintype S]
  [DecidableEq R] [DecidableEq S] {n : ℕ} {c : Comb T X Y n}
  {b : Base T E n} {I : Finset (Fin n)} {v : Fin n → Space c E R → ℂ}
  {t : Fin n}

def prior {H : Type} [AddCommMonoid H] (I : Finset (Fin n)) (v : Fin n → H) (t : Fin n) :=
  ∑ s ∈ I with s < t, v s

namespace Base

omit [Fintype R] in
theorem earlier {u : Space c E R → ℂ} {s : Fin n} (hu : u ∈ sector c R (b.last s))
    (hs : s < t) : u ∈ sector c R (b.before t.val) :=
  sector_mono (fun _ hA j hj => hA.1 j (le_trans hs hj)) hu

omit [Fintype R] in
theorem prior_before (hv : ∀ s ∈ I, v s ∈ sector c R (b.last s)) (t : Fin n) :
    prior I v t ∈ sector c R (b.before t.val) := by
  apply Submodule.sum_mem
  intro s hs
  obtain ⟨hI,ht⟩ := Finset.mem_filter.mp hs
  exact earlier (hv s hI) ht

theorem prior_bound (hv : ∀ s ∈ I, v s ∈ sector c R (b.last s)) (t : Fin n) :
    weight (prior I v t) ≤ weight (∑ s ∈ I, v s) := by
  rw [sum_last _ _ hv, prior, sum_last _ _ (fun s hs => hv s (Finset.mem_filter.mp hs).1)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => weight_nonneg _)

theorem prefix_test (hv : ∀ s ∈ I, v s ∈ sector c R (b.last s)) (ht : t ∉ I)
    (M : Matrix (S × E) (R × E) ℂ) :
    weight (touch c t M (prior I v t)) ≤ weight (touch c t M (∑ s ∈ I, v s)) := by
  let J := I.filter fun s => ¬s < t
  have he : ∑ s ∈ I, v s = prior I v t + ∑ s ∈ J, v s :=
    (Finset.sum_filter_add_sum_filter_not I (fun s => s < t) v).symm
  have hz : overlap (touch c t M (prior I v t))
      (∑ s ∈ J, touch c t M (v s)) = 0 := by
    rw [overlap_sum_right]
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨hI,hst⟩ := Finset.mem_filter.mp hs
    have hts : t < s := lt_of_le_of_ne (le_of_not_gt hst) (fun e => ht (e ▸ hI))
    refine before_last (touch_before hts M ?_) (touch_last hts M (hv s hI))
    exact sector_mono (fun _ hA j hj => hA j (le_trans (le_of_lt hts) hj)) (prior_before hv t)
  rw [he, map_add, map_sum, weight_add_orthogonal hz]
  exact le_add_of_nonneg_right (weight_nonneg _)

theorem prefix_test_erase (hv : ∀ s ∈ I, v s ∈ sector c R (b.last s)) (ht : t ∈ I)
    (M : Matrix (S × E) (R × E) ℂ) :
    weight (touch c t M (prior I v t)) ≤ 2 *
      (weight (touch c t M (∑ s ∈ I, v s)) + weight (touch c t M (v t))) := by
  have he : prior I v t = prior (I.erase t) v t := by
    unfold prior
    congr 1
    ext s
    simp [and_assoc]
    exact fun _ h => ne_of_lt h
  rw [he]
  refine (prefix_test (I := I.erase t) (fun s hs => hv s (Finset.mem_of_mem_erase hs))
    (Finset.notMem_erase t I) M).trans ?_
  rw [← Finset.sum_erase_add _ _ ht, map_add]
  have hz := weight_add_le (touch c t M (∑ s ∈ I.erase t, v s) + touch c t M (v t))
    ((-1 : ℂ) • touch c t M (v t))
  rw [weight_scale] at hz
  simpa using hz

end Base
end QuantumSwitch.Accuracy.Lower.Frame
