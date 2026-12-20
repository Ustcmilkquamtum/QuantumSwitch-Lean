import Accuracy.Lower.Frame.IdealDiagram

/-!
# The mixed derivative of the physical response

The coefficient array is computed with identity filters. Selecting
one factor in each of the two metric products inserts exactly the two
private signals in the physical history. Summing over the two choices
of occurrences recovers the mixed derivative of the same diagram.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {k n : ℕ} {C : Protocol k n}

private theorem sum_grid {J : Type} (S T : Finset (Fin n)) (I : Finset J)
    (f : Fin n → Fin n → J → ℂ) :
    (∑ s ∈ S, ∑ t ∈ T, ∑ j ∈ I, f s t j) =
      ∑ j ∈ I, ∑ s ∈ S, ∑ t ∈ T, f s t j := by
  conv => lhs; arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

namespace Location

def diagram (C : Protocol k n) (A B : Location k n) : Diagram k (RawIndex C) where
  first a := ⟨n,A.slots,a.1.1,a.2⟩
  second a := ⟨n,B.slots,a.1.1,a.2⟩

variable [NeZero k]

def rawData (C : Protocol k n) (A B : Location k n) : Array2 k (RawIndex C) :=
  fun a i j => coefficient (C := C)
    (readPair (physicalKraus C (B.raw.family A.raw)) 0 B.V 0)
    (readPair (physicalKraus C (B.raw.family A.raw)) 0 B.V 1) i j a

variable {A B : Location k n}

theorem raw_observe (C : Protocol k n) (A B : Location k n) (i j : Pair k)
    (M : PrivateFactors k n) :
    observe (unitEntry i) (unitEntry j) (reduced C B.raw A.raw 0 0)
      (act C M (reduced C B.raw A.raw 0 1)) =
      ∑ a, rawData C A B a i j * kernel M a.1.1 a.2 := by
  rw [reduced_packed,reduced_packed,observe_kernel]
  rfl

theorem rho_physical (C : Protocol k n) (hd : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ) (i j : Pair k) :
    rho (physicalKraus C (B.family A)) B.V i j =
      (diagram C A B).read A.G.Z B.G.Z i j (rawData C A B) := by
  have he : rho (physicalKraus C (B.family A)) B.V i j =
      observe (unitEntry i) (unitEntry j) (reduced C B A 0 0) (reduced C B A 0 1) := by
    rw [reduced_packed,reduced_packed,observe_packed]
    rfl
  rw [he,reduced_lift C B A 0 0,reduced_lift C B A 0 1,observe_filters,raw_observe]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (rawData C A B a i j * ·) (untouched_kernel hd hu _ _)

theorem marked_observe (C : Protocol k n) (hd : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ) {s t : Fin n} (hs : s ∈ A.slots) (ht : t ∈ B.slots)
    (p r l i j : Pair k) :
    observe (unitEntry i) (unitEntry j) (reduced C B A 0 0)
      (pairMark A B s t p r l (reduced C B A 0 1)) =
    ∑ a, rawData C A B a i j *
      (selected A.slots a.1.1 a.2 A.G.Z s p r * selected B.slots a.1.1 a.2 B.G.Z t p l) := by
  have hne : t ≠ s := fun h => Finset.disjoint_left.mp hd hs (h ▸ ht)
  rw [reduced_lift C B A 0 0,reduced_lift C B A 0 1,mark_lift _ _ hne,
    observe_filters,raw_observe]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (rawData C A B a i j * ·) (marked_kernel hd hu hs ht p r l _ _)

theorem pairTerm_raw (C : Protocol k n) (hd : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ) {s t : Fin n} (hs : s ∈ A.slots) (ht : t ∈ B.slots)
    (I : Finset (Pair k)) (P D : CMatrix (Pair k)) :
    pairTerm A B I P D (reduced C B A 0 0) (reduced C B A 0 1) s t =
      ((k : ℂ)⁻¹)^3 * ∑ p ∈ I, ∑ l, ∑ r, ∑ i, ∑ j, P i r * D j l *
        ∑ a, rawData C A B a i j *
          (selected A.slots a.1.1 a.2 A.G.Z s p r * selected B.slots a.1.1 a.2 B.G.Z t p l) := by
  simp only [pairTerm,observe_parts,marked_observe C hd hu hs ht]

set_option maxHeartbeats 600000 in
theorem mixed_diagram (C : Protocol k n) (hd : Disjoint A.slots B.slots)
    (hu : A.slots ∪ B.slots = Finset.univ) (I : Finset (Pair k)) (P D : CMatrix (Pair k)) :
    mixed C A B I P D =
      (diagram C A B).response I A.G.Z B.G.Z P D (rawData C A B) := by
  rw [mixed_sum C hd,Diagram.response_apply]
  trans ∑ s ∈ A.slots, ∑ t ∈ B.slots,
    ((k : ℂ)⁻¹)^3 * ∑ p ∈ I, ∑ l, ∑ r, ∑ i, ∑ j, P i r * D j l *
      ∑ a, rawData C A B a i j *
        (selected A.slots a.1.1 a.2 A.G.Z s p r * selected B.slots a.1.1 a.2 B.G.Z t p l)
  · exact Finset.sum_congr rfl fun _ hs =>
      Finset.sum_congr rfl fun _ ht => pairTerm_raw C hd hu hs ht I P D
  simp only [← Finset.mul_sum]
  apply congrArg (((k : ℂ)⁻¹)^3 * ·)
  iterate 5
    rw [sum_grid]
    apply Finset.sum_congr rfl
    intro _ _
  simp only [← Finset.mul_sum]
  congr 1
  rw [sum_grid]
  apply Finset.sum_congr rfl
  intro a _
  simp only [← Finset.mul_sum, diagram, Word.diff, variation]
  rw [Finset.sum_mul]

end Location
end QuantumSwitch.Accuracy.Lower.Frame
