import Paper.Lower.Pattern.Enumeration

/-!
# Reading the two compressed derivative vectors from the records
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

variable {N : ℕ} {T X L : Register} {R : Type} [Fintype R] [DecidableEq R]
  (c : Comb T X (L.tensor T) N) (ι : R ↪ T × T) (A B : Finset (Fin N))
  (G : Family T (T × T) N) (z : T × X → ℂ) (l : L) (d : T × T)
  (W V : Matrix (T × R) T ℂ) (hd : Disjoint A B)

def flatten {I : Type} (w : I → R → R → ℂ) (x : I × R × R) : ℂ := w x.1 x.2.1 x.2.2

omit [DecidableEq R] in
theorem flatten_weight {I : Type} [Fintype I] (w : I → R → R → ℂ) :
    weight (flatten w) = ∑ o, ∑ i, ∑ j, ‖w o i j‖^2 := by
  simp only [weight,flatten,Fintype.sum_prod_type]

omit [DecidableEq R] in
theorem flatten_overlap {I : Type} [Fintype I] (u v : I → R → R → ℂ) :
    overlap (flatten u) (flatten v) = ∑ o, ∑ i, ∑ j, conj (u o i j) * v o i j := by
  simp only [overlap,flatten,Fintype.sum_prod_type]

theorem empty_vectors [Nonempty T] (hd : Disjoint A B) (he : A = ∅ ∨ B = ∅) :
    w0 (F c ι A B G z l) W V = 0 ∧ w1 (F c ι A B G z l) W V = 0 := by
  have d : T × T := Classical.arbitrary _
  constructor
  · funext o i j
    rw [insert0 W V c ι A B G z l d hd]
    rcases he with h|h <;> simp [h]
  · funext o i j
    rw [insert1 W V c ι A B G z l d hd]
    rcases he with h|h <;> simp [h]

variable {m n : ℕ} (ha : A.card = m+1) (hb : B.card = n+1)

theorem collect₀ :
    (tracks A B hd ha hb).collect ι d (H c (filling ι A B G W V) z l d) =
      flatten (w0 (F c ι A B G z l) W V) := by
  funext ⟨o,i,j⟩
  rw [flatten,insert0 W V c ι A B G z l d hd]
  exact tracks_sum A B hd ha hb (fun p t =>
    reinsert ι d p t (H c (filling ι A B G W V) z l d p t) o i j)

theorem collect₁ :
    (tracks A B hd ha hb).collect ι d (fun p t => H c (filling ι A B G W V) z l d t p) =
      flatten (w1 (F c ι A B G z l) W V) := by
  funext ⟨o,i,j⟩
  rw [flatten,insert1 W V c ι A B G z l d hd]
  exact tracks_sum A B hd ha hb (fun p t =>
    reinsert ι d p t (H c (filling ι A B G W V) z l d t p) o i j)

end

end QuantumSwitch.Paper.Lower.Pattern
