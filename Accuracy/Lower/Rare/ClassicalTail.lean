import Paper.Lower.Reverse.Tail

/-!
# Tail bound from prescribed subsets

No independence of the physical activation flags is assumed. Each
prescribed subset is estimated before summing over choices of positions.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Finset

variable {n m : ℕ} {X : Type} [Fintype X]

theorem subset_tail (S : X → Finset (Fin n)) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {p : ℝ} (hm : 0 < m) (hp : 16 * n * p ≤ m)
    (h : ∀ A : Finset (Fin n), (∑ x, if A ⊆ S x then w x else 0) ≤ p^A.card)
    (hn : 0 ≤ p) :
    (∑ x, if m < (S x).card then w x else 0) ≤ ((4:ℝ)⁻¹)^m := by
  let D := powersetCard m (univ : Finset (Fin n))
  let f (A : Finset (Fin n)) x := if A ⊆ S x then w x else 0
  have hf (A : Finset (Fin n)) (x : X) : 0 ≤ f A x := by
    unfold f
    split
    · exact hw x
    · exact le_rfl
  have he (x : X) : (if m < (S x).card then w x else 0) ≤ ∑ A ∈ D, f A x := by
    split
    · rename_i ht
      obtain ⟨A,hA,hc⟩ := Finset.exists_subset_card_eq ht.le
      have hd : A ∈ D := mem_powersetCard.mpr ⟨subset_univ _,hc⟩
      exact (show w x = f A x from (ite_eq_left hA).symm).le.trans
        (single_le_sum (f := fun A => f A x) (fun A _ => hf A x) hd)
    · exact sum_nonneg fun A _ => hf A x
  have hd (A : Finset (Fin n)) (hA : A ∈ D) : (∑ x, f A x) ≤ p^m :=
    (h A).trans_eq (by rw [(mem_powersetCard.mp hA).2])
  refine (sum_le_sum (fun x _ => he x)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum hd).trans ?_
  rw [sum_const,nsmul_eq_mul,show D.card = n.choose m by simp [D]]
  have hh : (m : ℝ)^m * n.choose m ≤ (4 * (n:ℝ))^m := by
    exact_mod_cast Paper.Lower.Reverse.scaled_choose n m
  have hr : 0 < (m : ℝ) := by exact_mod_cast hm
  apply (mul_le_mul_iff_right₀ (pow_pos hr m)).mp
  rw [← mul_assoc,← mul_pow]
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hn _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hp]) _

end QuantumSwitch.Accuracy.Lower.Rare
