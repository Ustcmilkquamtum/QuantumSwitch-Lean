import Accuracy.Lower.Frame.PairMerge

/-!
# Separating the two metric variables

The private labels split the tensor product over the two disjoint
sets of occurrences. The first variation of either product is the
sum of the products with one metric replaced by a matrix unit.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Function

variable {k n : ℕ} {C : Protocol k n}

def path (J : Finset (Fin n)) (h g : Fin n → Private k) (Z : CMatrix (Pair k)) : ℂ :=
  ∏ t ∈ J, metric Z (h t) (g t)

def selected (J : Finset (Fin n)) (h g : Fin n → Private k) (Z : CMatrix (Pair k))
    (s : Fin n) (u r : Pair k) : ℂ :=
  ∏ t ∈ J, (if t = s then insertion u r else metric Z) (h t) (g t)

def variation (J : Finset (Fin n)) (h g : Fin n → Private k) (Z : CMatrix (Pair k))
    (u r : Pair k) : ℂ :=
  ∑ s ∈ J, selected J h g Z s u r

theorem selected_erase {J : Finset (Fin n)} {s : Fin n} (hs : s ∈ J)
    (h g : Fin n → Private k) (Z : CMatrix (Pair k)) (u r : Pair k) :
    selected J h g Z s u r =
      insertion u r (h s) (g s) * path (J.erase s) h g Z := by
  rw [selected,← Finset.mul_prod_erase _ _ hs,ite_eq_left rfl,path]
  congr 1
  exact Finset.prod_congr rfl fun t ht => by rw [ite_eq_right (Finset.mem_erase.mp ht).1]

private theorem kernel_split (M N L : PrivateFactors k n) {S T : Finset (Fin n)}
    (hd : Disjoint S T) (hu : S ∪ T = Finset.univ)
    (hs : ∀ t ∈ S, M t = N t) (ht : ∀ t ∈ T, M t = L t)
    (h g : Fin n → Private k) :
    kernel M h g =
      (∏ t ∈ S, N t (h t) (g t)) * ∏ t ∈ T, L t (h t) (g t) := by
  rw [kernel,Matrix.of_apply,← hu,Finset.prod_union hd]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun t h => by rw [hs t h])
    (Finset.prod_congr rfl fun t h => by rw [ht t h])

namespace Location

variable {A B : Location k n} {s t : Fin n}

def untouched (B A : Location k n) : PrivateFactors k n :=
  fun j => (B.filters A j)ᴴ * B.filters A j

def markedFilters (A B : Location k n) (s t : Fin n) (p r l : Pair k) : PrivateFactors k n :=
  update (update (B.filters A) s (A.G.signal 0 1 p (unitEntry r) * B.filters A s))
    t (B.G.signal 0 1 p (unitEntry l) * B.filters A t)

def markedMetrics (A B : Location k n) (s t : Fin n) (p r l : Pair k) : PrivateFactors k n :=
  fun j => (B.filters A j)ᴴ * markedFilters A B s t p r l j

theorem untouched_kernel (hd : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ) (h g : Fin n → Private k) :
    kernel (B.untouched A) h g =
      path A.slots h g A.G.Z * path B.slots h g B.G.Z := by
  apply kernel_split _ (fun _ => metric A.G.Z) (fun _ => metric B.G.Z) hd hu
  · intro j hj
    simp [untouched,filters,labels,Finset.disjoint_left.mp hd hj,Geometry.gram_metric]
  · intro j hj
    simp [untouched,filters,labels,hj,Geometry.gram_metric]

theorem marked_kernel (hd : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ) (hs : s ∈ A.slots) (ht : t ∈ B.slots)
    (p r l : Pair k) (h g : Fin n → Private k) :
    kernel (markedMetrics A B s t p r l) h g =
      selected A.slots h g A.G.Z s p r * selected B.slots h g B.G.Z t p l := by
  apply kernel_split _ (fun j => if j = s then insertion p r else metric A.G.Z)
    (fun j => if j = t then insertion p l else metric B.G.Z) hd hu
  · intro j hj
    have hne : j ≠ t := fun he => Finset.disjoint_left.mp hd hj (he.symm ▸ ht)
    have hL : B.filters A j = A.G.liftMatrix := by
      simp [filters,labels,Finset.disjoint_left.mp hd hj]
    by_cases he : j = s
    · subst j
      simp [markedMetrics,markedFilters,hne,hL,Geometry.cancel_signal]
    · simp [markedMetrics,markedFilters,hne,he,hL,Geometry.gram_metric]
  · intro j hj
    have hne : j ≠ s := fun he => Finset.disjoint_left.mp hd hs (he ▸ hj)
    have hL : B.filters A j = B.G.liftMatrix := by simp [filters,labels,hj]
    by_cases he : j = t
    · subst j
      simp [markedMetrics,markedFilters,hL,Geometry.cancel_signal]
    · simp [markedMetrics,markedFilters,hne,he,hL,Geometry.gram_metric]

theorem mark_lift (A B : Location k n) (hne : t ≠ s) (p r l : Pair k) (v : State C) :
    pairMark A B s t p r l (act C (B.filters A) v) =
      act C (markedFilters A B s t p r l) v := by
  rw [pairMark,act_record,act_record,update_of_ne hne,markedFilters]

end Location
end QuantumSwitch.Accuracy.Lower.Frame
