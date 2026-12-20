import Accuracy.TwoSidedCorrection.Swap

/-!
# The collective symmetry of the swap estimator

The same operator on every active factor commutes with exchange. When the
one-register purification is fixed by that operator, the ancillas drop
out of its action on the program embedding.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Finset
open scoped Kronecker

noncomputable section

variable {ι α r : Type*} [Fintype ι] [Fintype α] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq r]

def collective (ι r : Type*) [Fintype ι] [DecidableEq r] (S : Matrix α α ℂ) :=
  (S ⊗ₖ copies ι S) ⊗ₖ (1 : Matrix (ι → r) (ι → r) ℂ)

omit [Fintype α] [Fintype r] [DecidableEq α] [DecidableEq ι] in
theorem collective_adjoint (S : Matrix α α ℂ) (hs : Sᴴ = S) :
    (collective ι r S)ᴴ = collective ι r S := by
  rw [collective, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    copies_adjoint, hs]

omit [Fintype α] [DecidableEq α] in
theorem exchange_kernel (S : Matrix α α ℂ) (i : ι) (x y : α × (ι → α)) :
    (S ⊗ₖ copies ι S) (exchange i x) y = (S ⊗ₖ copies ι S) x (exchange i y) := by
  simp only [Matrix.kroneckerMap_apply, copies, Matrix.of_apply, exchange]
  have hleft : (∏ j, S (Function.update x.2 i x.1 j) (y.2 j)) =
      S x.1 (y.2 i) * ∏ j ∈ univ.erase i, S (x.2 j) (y.2 j) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp
    · exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hright : (∏ j, S (x.2 j) (Function.update y.2 i y.1 j)) =
      S (x.2 i) y.1 * ∏ j ∈ univ.erase i, S (x.2 j) (y.2 j) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp
    · exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hleft, hright, mul_left_comm]

theorem collective_commutes (S : Matrix α α ℂ) (i : ι) :
    Commute (collective ι r S) (swap i) := by
  have hh (x : (α × (ι → α)) × (ι → r)) (y : (α × (ι → α)) × (ι → r)) :
      (exchange i x.1,x.2) = y ↔ x = (exchange i y.1,y.2) := by
    constructor
    · rintro rfl
      simp [exchange_twice]
    · rintro rfl
      simp [exchange_twice]
  show collective ι r S * swap i = swap i * collective ι r S
  rw [swap, act_apply]
  ext x y
  simp [act, Matrix.mul_apply, hh, collective]
  exact Or.inl (exchange_kernel S i x.1 y.1).symm

theorem collective_intertwines (S : Matrix α α ℂ) (χ : Matrix α r ℂ) (h : S * χ = χ) :
    collective ι r S * embed α (copies ι χ) = embed α (copies ι χ) * S := by
  have hχ : copies ι S * copies ι χ = copies ι χ := by rw [copies_mul, h]
  ext ⟨⟨a,u⟩,z⟩ b
  have hu : ∑ v, copies ι S u v * copies ι χ v z = copies ι χ u z := by
    rw [← Matrix.mul_apply, hχ]
  simp [collective, embed, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, sum_ite_irrel, mul_assoc, ← Finset.mul_sum, hu, mul_comm]

end

end QuantumSwitch.Accuracy.TwoSided.Program
