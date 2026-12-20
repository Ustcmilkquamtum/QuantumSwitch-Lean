import Accuracy.Lower.Frame.Active

/-!
# Hilbert–Schmidt estimates for the metric scores

The squared Hilbert–Schmidt norm is unchanged by reshuffling.
Consequently the exposed observable costs only one square root of
the dimension of the projection, even for non-Hermitian scores.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y] {M N : Matrix Y X ℂ} {a b : ℝ}

def hsWeight (M : Matrix Y X ℂ) : ℝ := ∑ i, weight (M i)

theorem hs_bound (M : Matrix Y X ℂ) : Bound (hsWeight M) M := by
  intro v
  rw [hsWeight,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := overlap_sq (fun x => conj (M i x)) v
  rw [weight_conj] at h
  simpa only [overlap, starRingEnd_self_apply,Matrix.mulVec,dotProduct] using h

theorem hs_of_bound [DecidableEq X] (h : Bound a M) :
    hsWeight M ≤ Fintype.card X * a := by
  have hm (j : X) : weight (fun i => M i j) ≤ a := by
    have hc : M *ᵥ ket j = fun i => M i j := by
      funext i
      simp [ket,Matrix.mulVec,dotProduct]
    have hw : weight (ket j) = 1 := by
      apply Complex.ofReal_injective
      rw [← overlap_self]
      simp
    simpa only [hw,hc,mul_one] using h (ket j)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hm j)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  rw [hsWeight]
  simp only [weight] at *
  rw [Finset.sum_comm]
  exact ht

theorem hs_of_entries {a : ℝ} (h : ∀ i j, ‖M i j‖ ≤ a) :
    hsWeight M ≤ Fintype.card Y * (Fintype.card X * a^2) := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  simpa only [hsWeight,weight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using ht

theorem weight_neg (v : X → ℂ) : weight (-v) = weight v := by simp [weight]

theorem Bound.sub (hM : Bound a M) (hN : Bound b N) : Bound (2*(a+b)) (M-N) := by
  intro v
  rw [Matrix.sub_mulVec,sub_eq_add_neg]
  refine (weight_add_le _ _).trans ?_
  rw [weight_neg,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hM v) (hN v)) (by norm_num)

variable {h k : ℕ}

theorem hs_reshuffle (D : CMatrix (Pair k)) : hsWeight (reshuffle D) = hsWeight D := by
  simp only [hsWeight,weight,reshuffle,Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem hs_realign (D : BlockArray h k) : hsWeight (realign D) = hsWeight D := by
  simp only [hsWeight,weight,realign,Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem score_bound {S T : Matrix (Pair k) (Pair h) ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hS : Bound (B*k^4) S) (hT : Bound (B*k^4) T) :
    Bound ((B*(k:ℝ)^5)^2) (reshuffle (S * Tᵀ)) := by
  have ht := (hT.transpose (by positivity)).comp hS (by positivity)
  apply (hs_bound _).mono
  rw [hs_reshuffle]
  refine (hs_of_bound ht).trans (le_of_eq ?_)
  simp only [Pair,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

end QuantumSwitch.Accuracy.Lower.Frame
