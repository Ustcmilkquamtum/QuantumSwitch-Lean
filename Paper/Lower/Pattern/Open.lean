import Paper.Lower.Pattern.Insertion
import Paper.Lower.Pattern.TestWeight

/-!
# Vacancies, embedding back into the records, and testing probabilities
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

variable {n : ℕ} {p t : Fin n} {R E K : Type} [Fintype R] [DecidableEq E]

/-- Fill both vacancies with normalized maximally entangled pairs, retaining
the other records and the spectator. -/
def reinsert (ι : R ↪ E) (d : E) (p t : Fin n)
    (h : ((Fin n → E) × K) → ℂ) (o : (Fin n → E) × K) (i j : R) : ℂ :=
  if o.1 p = ι i ∧ o.1 t = ι j then
    (Fintype.card R : ℂ)⁻¹ * h (pair p t o.1 d d, o.2) else 0

theorem reinsert_swap (ι : R ↪ E) (d : E) (hpt : p ≠ t)
    (h : ((Fin n → E) × K) → ℂ) (o : (Fin n → E) × K) (i j : R) :
    reinsert ι d p t h o i j = reinsert ι d t p h o j i := by
  simp only [reinsert,pair_swap hpt,and_comm]

variable {T X L : Register} (c : Comb T X (L.tensor T) n)
  (G : Family T (T × T) n) (z : T × X → ℂ) (l : L) (d : T × T)

/-- Test with three normalized Bell bras. The two vacated records are set
to the same arbitrary value, so contributions have a common codomain. -/
def H (p t : Fin n) : Records c → ℂ :=
  bras c l d p t (openings c G z p t)

theorem H_weight [Nonempty T] (hpt : p ≠ t) :
    weight (H c G z l d p t) =
      weight (control c l (test c p t (openings c G z p t))) :=
  bras_weight c l d hpt _

theorem H_push (ι : R ↪ T × T) (hpt : p ≠ t) (o : Records c) (i j : R) :
    reinsert ι d p t (H c G z l d p t) o i j =
      ((Fintype.card R : ℂ)⁻¹ * β T^5) *
        ∑ a, ∑ b, ∑ u, units c G z l ι p t i j a b u o := by
  rw [reinsert]
  by_cases h : o.1 p = ι i ∧ o.1 t = ι j
  · rw [ite_eq_left h,H,bras_at]
    simp only [slot_unit c G z l ι hpt o i j _ _ _ h.1 h.2, ← Finset.mul_sum]
    ring
  · rw [ite_eq_right h]
    simp [units_out c G z l ι hpt o i j _ _ _ h]

end

end QuantumSwitch.Paper.Lower.Pattern
