import Paper.Lower.Pattern.Lists

/-!
# Chronological enumeration and the two directed reverse sums
-/

namespace QuantumSwitch.Paper.Lower.Pattern

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Haar (BiPoly BiHom bvalue mixed)
open QuantumSwitch.Paper.Lower.Reverse
open QuantumSwitch.Paper.Lower.Environment
open scoped ComplexConjugate

noncomputable section

open Coherent (Lists)

variable {N m n : ℕ} (A B : Finset (Fin N)) (hd : Disjoint A B)
  (ha : A.card = m+1) (hb : B.card = n+1)

def tracks (hd : Disjoint A B) (ha : A.card = m+1) (hb : B.card = n+1) :
    Lists N (m+1) (n+1) where
  left := A.orderEmbOfFin ha
  right := B.orderEmbOfFin hb
  sep i j h := Finset.disjoint_left.mp hd (A.orderEmbOfFin_mem ha i)
    (h.symm ▸ B.orderEmbOfFin_mem hb j)

variable {Y : Type} [AddCommMonoid Y]

theorem ordered_sum {m : ℕ} (h : A.card = m) (f : Fin N → Y) :
    ∑ i, f (A.orderEmbOfFin h i) = ∑ p ∈ A, f p := by
  refine Finset.sum_bij (fun i _ => A.orderEmbOfFin h i)
    (fun i _ => A.orderEmbOfFin_mem h i) (fun _ _ _ _ h' => (A.orderEmbOfFin h).injective h') ?_
    (fun _ _ => rfl)
  intro p hp
  have he : p ∈ Set.range (A.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]; exact hp
  obtain ⟨i,rfl⟩ := he
  exact ⟨i,Finset.mem_univ _,rfl⟩

theorem tracks_sum (f : Fin N → Fin N → Y) :
    (∑ p, ∑ t, f ((tracks A B hd ha hb).left p) ((tracks A B hd ha hb).right t)) =
      ∑ p ∈ A, ∑ t ∈ B, f p t := by
  change (∑ p, ∑ t, f (A.orderEmbOfFin ha p) (B.orderEmbOfFin hb t)) = _
  simp only [ordered_sum]
  exact ordered_sum A ha (fun p => ∑ t ∈ B, f p t)

variable {T X L : Register} (c : Comb T X (L.tensor T) N)
  (G : Family T (T × T) N) (z₀ z₁ : T × X → ℂ) (l₀ l₁ : L) (d : T × T)

/-- Actual joint Bell projection probability, restricted to queries
in reverse physical order. -/
def reversed {N : ℕ} (c : Comb T X (L.tensor T) N)
    (G : Family T (T × T) N) (z : T × X → ℂ) (l : L) (A B : Finset (Fin N)) : ℝ :=
  ∑ p ∈ A, ∑ t ∈ B.filter (· < p), weight (control c l (test c p t (openings c G z p t)))

theorem reversed_weight [Nonempty T] (z : T × X → ℂ) (l : L) :
    (∑ p ∈ A, ∑ t ∈ B, if t < p then weight (H c G z l d p t) else 0) =
      reversed c G z l A B := by
  simp only [reversed,← Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t ht => ?_
  exact H_weight c G z l d (Finset.mem_filter.mp ht).2.ne.symm

theorem penalty_eq [Nonempty T] :
    (tracks A B hd ha hb).penalty (fun p t => H c G z₁ l₁ d t p) (H c G z₀ l₀ d) =
      reversed c G z₀ l₀ A B + reversed c G z₁ l₁ B A := by
  rw [Lists.penalty,tracks_sum A B hd ha hb (fun p t =>
    (if p < t then weight (H c G z₁ l₁ d t p) else 0) +
    (if t < p then weight (H c G z₀ l₀ d p t) else 0))]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm,reversed_weight,reversed_weight,add_comm]

end

end QuantumSwitch.Paper.Lower.Pattern
