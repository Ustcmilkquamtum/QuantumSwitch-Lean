import Paper.Lower.Flags.Move
import Paper.Lower.Reverse

/-!
# Circuits with marked slots and the exact change of two mask bits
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

variable {n : ℕ} {T X L : Register} [Nonempty T]
    (c : Comb T X (L.tensor T) n) (b : Base T (T × T) n)
    (A B : Finset (Fin n)) (z : T × X → ℂ) (l : L)

def all (T : Register) [Nonempty T] (n : ℕ) : Base T (T × T) n where
  family _ := replaced T
  iso _ := replaced_iso T

def marked (s : Finset (Fin n)) : Base T (T × T) n where
  family i := if i ∈ s then replaced T else b.family i
  iso i := by
    split
    · exact replaced_iso T
    exact b.iso i

theorem marked_insert (p t : Fin n) (s : Finset (Fin n)) :
    inserted (marked b s).family p t (replaced T) (replaced T) =
      (marked b (insert t (insert p s))).family := by
  funext i
  by_cases hp : i = p
  · subst i; simp [marked,inserted]
  by_cases ht : i = t
  · subst i; simp [marked,inserted,hp]
  simp [marked,inserted,hp,ht]

def score (p t : Fin n) (s : Finset (Fin n)) : ℝ :=
  if t < p then weight (control c l (test c p t (prepared c (marked b s).family z))) else 0

theorem reversed_eq (s : Finset (Fin n)) :
    reversed c (marked b s).family z l (A \ s) (B \ s) =
      ∑ p ∈ A \ s, ∑ t ∈ B \ s, score c b z l p t (insert t (insert p s)) := by
  simp only [reversed,Finset.sum_filter,score,openings,marked_insert]

/-- Pointwise change of variables between two openings and two replacement
bits. No independence assumption about the data entering the slots is used. -/
theorem reweight (η : ℝ) (hd : Disjoint A B) :
    η^2 * (∑ s, prob η s * reversed c (marked b s).family z l (A \ s) (B \ s)) =
      (1-η)^2 * (∑ s, prob η s *
        (∑ p ∈ A ∩ s, ∑ t ∈ B ∩ s, score c b z l p t s)) := by
  simp only [reversed_eq]
  exact move_pairs η A B hd _

theorem marked_score (s : Finset (Fin n)) (hd : Disjoint A B)
    (ha : A.card ≤ Fintype.card T ^ 2) (hb : B.card ≤ Fintype.card T ^ 2)
    (hz : weight z = 1) :
    ∑ p ∈ A ∩ s, ∑ t ∈ B ∩ s, score c b z l p t s ≤
      9000 * (((A ∩ s).card : ℝ) + (B ∩ s).card) / (Fintype.card T : ℝ)^2 := by
  have hd' : Disjoint (A ∩ s) (B ∩ s) :=
    hd.mono (Finset.inter_subset_left) (Finset.inter_subset_left)
  have ha' := (Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := s))).trans ha
  have hb' := (Finset.card_le_card (Finset.inter_subset_left (s₁ := B) (s₂ := s))).trans hb
  have he : ∀ i ∈ (A ∩ s) ∪ (B ∩ s), (marked b s).family i = replaced T := by
    intro i hi
    have hh : i ∈ s := (Finset.mem_union.mp hi).elim (fun h => (Finset.mem_inter.mp h).2)
      (fun h => (Finset.mem_inter.mp h).2)
    exact ite_eq_left hh
  simp only [score,← Finset.sum_filter]
  exact reverse_control (A ∩ s) (B ∩ s) c l hd' ha' hb' he (prepared_mem c (marked b s) z)
    ((prepared_weight c (marked b s) z).trans hz)

end

end QuantumSwitch.Paper.Lower.Flags
