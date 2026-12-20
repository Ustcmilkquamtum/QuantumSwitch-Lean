import Paper.Lower.Pattern.Open

/-!
# Exact mixed derivative insertion formulas in both orders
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

variable {T X L : Register} {R : Type} [Fintype R] {n : ℕ}

/-- The factor is r/√d times the two factors 1/D, with D = d r. -/
def scale (T R : Type) [Fintype T] [Fintype R] : ℂ :=
  (Fintype.card R : ℂ) / (Real.sqrt (Fintype.card T) : ℂ) *
    (1 / ((Fintype.card (T × R) : ℂ) * Fintype.card (T × R)))

theorem scale_eq (T R : Type) [Fintype T] [Fintype R] :
    scale T R = (Fintype.card R : ℂ)⁻¹ * β T ^ 5 := by
  have hb : β T ^ 5 = β T * (β T ^ 2) ^ 2 := by ring
  rw [scale,hb,β_square,β,Fintype.card_prod,Nat.cast_mul]
  by_cases h : (Fintype.card R : ℂ) = 0
  · simp [h]
  rw [div_eq_mul_inv,one_div,mul_inv,mul_inv]
  field_simp

variable [DecidableEq R] {I : Type}
  (P : I → T → T → Polynomial T R) (W V : Matrix (T × R) T ℂ)

def w0 (o : I) (i j : R) : ℂ :=
  scale T R * ∑ a, ∑ b, ∑ u, bvalue W V (mixed ((u,i),a) ((b,j),u) (P o a b))

def w1 (o : I) (i j : R) : ℂ :=
  scale T R * ∑ a, ∑ b, ∑ u, bvalue W V (mixed ((b,i),u) ((u,j),a) (P o a b))

variable (c : Comb T X (L.tensor T) n) (ι : R ↪ T × T) (A B : Finset (Fin n))
  (G : Family T (T × T) n) (z : T × X → ℂ) (l : L) (d : T × T)

theorem sum_move {J : Type} [Fintype J] (g : J → Fin n → Fin n → ℂ) :
    (∑ x, ∑ p ∈ A, ∑ t ∈ B, g x p t) = ∑ p ∈ A, ∑ t ∈ B, ∑ x, g x p t := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem insert0 (hd : Disjoint A B) (o : Records c) (i j : R) :
    w0 (F c ι A B G z l) W V o i j =
      ∑ p ∈ A, ∑ t ∈ B, reinsert ι d p t (H c (filling ι A B G W V) z l d p t) o i j := by
  simp only [w0,F_mixed c ι A B G z l W V hd, sum_move A B, scale_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun t ht => ?_
  have hpt : p ≠ t := fun he => Finset.disjoint_left.mp hd hp (he.symm ▸ ht)
  rw [H_push c _ z l d ι hpt]
  simp only [Finset.mul_sum,units]

theorem insert1 (hd : Disjoint A B) (o : Records c) (i j : R) :
    w1 (F c ι A B G z l) W V o i j =
      ∑ p ∈ A, ∑ t ∈ B, reinsert ι d p t (H c (filling ι A B G W V) z l d t p) o i j := by
  simp only [w1,F_mixed c ι A B G z l W V hd, sum_move A B, scale_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun t ht => ?_
  have hpt : p ≠ t := fun he => Finset.disjoint_left.mp hd hp (he.symm ▸ ht)
  rw [reinsert_swap ι d hpt, H_push c _ z l d ι hpt.symm]
  simp only [Finset.mul_sum,units,inserted_swap _ hpt]

end

end QuantumSwitch.Paper.Lower.Pattern
