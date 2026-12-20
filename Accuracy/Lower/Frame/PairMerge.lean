import Accuracy.Lower.Frame.ProbePair

/-!
# Recombining the two physical orders

The private operators for two distinct labels commute. Consequently
each pair of occurrences contributes the same formula independently
of its order once the reference and output factors are identified.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Kronecker

variable {k n : ℕ} {C : Protocol k n}

private theorem merge_sum (S T : Finset (Fin n)) (hd : Disjoint S T)
    (f : Fin n → Fin n → ℂ) :
    (∑ s ∈ S, ∑ t ∈ T with t < s, f s t) +
      (∑ t ∈ T, ∑ s ∈ S with s < t, f s t) = ∑ s ∈ S, ∑ t ∈ T, f s t := by
  simp only [Finset.sum_filter]
  conv => lhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rcases lt_or_gt_of_ne (show s ≠ t from fun h =>
    Finset.disjoint_left.mp hd hs (h.symm ▸ ht)) with h | h <;> simp [h,not_lt_of_gt h]

namespace Location

def pairMark (A B : Location k n) (s t : Fin n) (p r l : Pair k) (v : State C) :=
  recordOp C (Fin k) t (B.G.signal 0 1 p (unitEntry l))
    (recordOp C (Fin k) s (A.G.signal 0 1 p (unitEntry r)) v)

def pairTerm (A B : Location k n) (I : Finset (Pair k)) (P D : CMatrix (Pair k))
    (u v : State C) (s t : Fin n) :=
  ((k : ℂ)⁻¹)^3 * ∑ p ∈ I, ∑ l, ∑ r,
    observe (part P r) (part D l) u (pairMark A B s t p r l v)

theorem correlation_entries (A B : Location k n) (I : Finset (Pair k))
    (P D : CMatrix (Pair k)) (u v : State C) (rev : Bool) :
    overlap u (correlation C A B 0 1 I rev P D v) =
      ∑ t ∈ B.slots, ∑ s ∈ A.slots with s < t,
        ((k : ℂ)⁻¹)^3 * ∑ p ∈ I, ∑ l, ∑ r, overlap u (entryTerm C A B 0 1 rev P D s t p l r v) := by
  simp only [correlation_expand, overlap_smul_right, overlap_sum_right,
    Finset.mul_sum, show ∀ a b : ℂ, a * (a * (a * b)) = a ^ 3 * b by intros; ring]

theorem first_entries (A B : Location k n) (I : Finset (Pair k))
    (P D : CMatrix (Pair k)) (u v : State C) :
    overlap u (correlation C B A 0 1 I false P D v) =
      ∑ s ∈ A.slots, ∑ t ∈ B.slots with t < s, pairTerm A B I P D u v s t := by
  rw [correlation_entries]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t ht
  have hst : s ≠ t := ne_of_gt (Finset.mem_filter.mp ht).2
  have he (p l r : Pair k) :
      overlap u (entryTerm C B A 0 1 false P D t s p l r v) =
        observe (part P r) (part D l) u (pairMark A B s t p r l v) := by
    have h := recordOp_touch (C := C) (R := Fin k) (S := Fin k) hst
      (A.G.signal 0 1 p (unitEntry r))
      ((1 : CMatrix (Fin k)) ⊗ₖ (B.G.signal 0 1 p (unitEntry l))) v
    change overlap u (endOut C (part D l) (refMap C (Private k) (part P r)
      (recordOp C (Fin k) s (A.G.signal 0 1 p (unitEntry r))
        (touch C t ((1 : CMatrix (Fin k)) ⊗ₖ (B.G.signal 0 1 p (unitEntry l))) v)))) = _
    rw [h]
    rfl
  simp only [pairTerm,he]

theorem mixed_sum {A B : Location k n} (C : Protocol k n) (hAB : Disjoint A.slots B.slots)
    (I : Finset (Pair k)) (P D : CMatrix (Pair k)) :
    mixed C A B I P D =
      ∑ s ∈ A.slots, ∑ t ∈ B.slots, pairTerm A B I P D (reduced C B A 0 0) (reduced C B A 0 1) s t := by
  rw [mixed,reply,forward,first_entries,correlation_entries]
  exact merge_sum A.slots B.slots hAB
    (pairTerm A B I P D (reduced C B A 0 0) (reduced C B A 0 1))

end Location
end QuantumSwitch.Accuracy.Lower.Frame
