import Accuracy.Lower.Frame.Stopping

/-!
# Sorting the three occurrences by time

Only the two earlier-label occurrences can coincide. The identities
hold in an arbitrary additive monoid, before taking any estimates.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

variable {n : ℕ} {H K : Type} [AddCommMonoid H] [AddCommMonoid K]

theorem prior_comm (I J : Finset (Fin n)) (f : Fin n → Fin n → H) :
    (∑ t ∈ J, ∑ u ∈ I with t < u, f u t) = ∑ u ∈ I, prior J (f u) u := by
  simp only [prior, Finset.sum_filter]
  rw [Finset.sum_comm]

theorem prior_total {t : Fin n} {I : Finset (Fin n)} (ht : t ∉ I)
    (f : Fin n → H) :
    (∑ u ∈ I, f u) = (∑ u ∈ I with t < u, f u) + prior I f t := by
  rw [prior, ← Finset.sum_filter_add_sum_filter_not I (fun u => t < u) f]
  congr 2
  ext u
  by_cases h : u = t
  · subst u; simp [ht]
  · simp [lt_iff_le_and_ne, h, Ne.symm h]

theorem prior_nested (I : Finset (Fin n)) (f : Fin n → H) {s t : Fin n} (hst : s < t) :
    prior (I.filter fun i => i < t) f s = prior I f s := by
  unfold prior
  congr 1
  ext u
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,lt_trans h.2 hst⟩,h.2⟩⟩

theorem prior_square (I : Finset (Fin n)) (t : Fin n) (f : Fin n → Fin n → H) :
    prior I (fun u => prior I (f u) t) t =
      prior I (fun u => prior I (f u) u) t +
      prior I (fun s => prior I (fun u => f u s) s) t +
      prior I (fun s => f s s) t := by
  let J := I.filter fun i => i < t
  have he : ∀ u s, f u s = (if s < u then f u s else 0) +
      (if u < s then f u s else 0) + (if u = s then f s s else 0) := by
    intro u s
    rcases lt_trichotomy u s with h | h | h
    · simp [h, not_lt_of_ge h.le, ne_of_lt h]
    · subst s; simp
    · simp [h, not_lt_of_ge h.le, ne_of_gt h]
  calc
    _ = ∑ u ∈ J, ∑ s ∈ J, ((if s < u then f u s else 0) +
          (if u < s then f u s else 0) + (if u = s then f s s else 0)) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => he u s
    _ = (∑ u ∈ J, prior J (f u) u) +
          (∑ s ∈ J, prior J (fun u => f u s) s) + ∑ s ∈ J, f s s := by
      simp only [Finset.sum_add_distrib, prior, Finset.sum_filter]
      congr 1
      · congr 1
        rw [Finset.sum_comm]
      · apply Finset.sum_congr rfl
        intro u hu
        simp [hu]
    _ = _ := by
      congr 1
      congr 1 <;> apply Finset.sum_congr rfl <;> intro s hs <;>
        exact prior_nested _ _ (Finset.mem_filter.mp hs).2

theorem prior_sort {I J : Finset (Fin n)} (hIJ : Disjoint I J)
    (L : Fin n → H →+ K) (f : Fin n → Fin n → H) :
    (∑ t ∈ J, ∑ u ∈ I, L t (prior I (f u) t)) =
      (∑ u ∈ I, prior J (fun t => L t (prior I (f u) t)) u) +
      (∑ t ∈ J, L t (prior I (fun u => prior I (f u) u) t)) +
      (∑ t ∈ J, L t (prior I (fun s => prior I (fun u => f u s) s) t)) +
      ∑ t ∈ J, L t (prior I (fun s => f s s) t) := by
  rw [← prior_comm I J (fun u t => L t (prior I (f u) t)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [prior_total (fun h => Finset.disjoint_left.mp hIJ h ht)]
  have he : prior I (fun u => L t (prior I (f u) t)) t =
      L t (prior I (fun u => prior I (f u) t) t) := (map_sum _ _ _).symm
  rw [he, prior_square, map_add, map_add, add_assoc, add_assoc, add_assoc]

end QuantumSwitch.Accuracy.Lower.Frame
