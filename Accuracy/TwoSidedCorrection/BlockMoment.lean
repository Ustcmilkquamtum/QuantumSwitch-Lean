import Accuracy.TwoSidedCorrection.Tracial

/-!
# Weighted fourth moments of sender blocks

The row estimates below use the exact fourth-moment compression from
(83). They also apply for d = 2, where the permutation Gram is singular.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Tracial

open Matrix Finset
open scoped ComplexOrder

noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

abbrev Blocks (ι σ : Type*) := ι → ι → Matrix σ σ ℂ

def blockMul (X Y : Blocks ι σ) (a c : ι) : Matrix σ σ ℂ := ∑ b, X a b * Y b c

def square (H : Blocks ι σ) : Blocks ι σ := blockMul H H

theorem blockMul_assoc (X Y Z : Blocks ι σ) :
    blockMul (blockMul X Y) Z = blockMul X (blockMul Y Z) := by
  funext i j
  simp only [blockMul, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
  exact sum_comm

/-- The hypotheses imported from the resource lemma in sender coordinates.
There is no normalization or faithfulness assumption on ρ in this lemma. -/
structure BlockMoment (ρ : Matrix σ σ ℂ) (H : Blocks ι σ) (μ : ℝ) : Prop where
  positive : ρ.PosSemidef
  adjoint : ∀ i j, (H i j)ᴴ = H j i
  comm : ∀ i j, Commute ρ (H i j)
  moment : ∀ i, tau ρ (square (square H) i i) = (μ : ℂ)

/-- The tensor in (90). The first and second triples are its row and
column coordinate lists respectively. -/
def tensor (ρ : Matrix σ σ ℂ) (H : Blocks ι σ) (a c e b k f : ι) : ℂ :=
  tau ρ (H a b * square H c k * H e f)

namespace BlockMoment

variable {ρ : Matrix σ σ ℂ} {H : Blocks ι σ} {μ : ℝ} (h : BlockMoment ρ H μ)

include h

theorem square_adjoint (i j : ι) : (square H i j)ᴴ = square H j i := by
  simp only [square, blockMul, Matrix.conjTranspose_sum, conjTranspose_mul, h.adjoint]

theorem second_row (i : ι) : ∑ j, second ρ (square H i j) = μ := by
  simp only [second, h.square_adjoint, ← Complex.re_sum, ← tau_sum]
  exact congrArg Complex.re (h.moment i)

theorem second_le (i j : ι) : second ρ (square H i j) ≤ μ := by
  rw [← h.second_row i]
  exact single_le_sum (f := fun k => second ρ (square H i k))
    (fun k _ => second_nonneg h.positive _) (mem_univ j)

theorem nonneg (i : ι) : 0 ≤ μ :=
  (second_nonneg h.positive _).trans (h.second_le i i)

/-- Expanding the positive diagonal square gives nonnegative cross terms.
Keeping only the diagonal of this expansion controls the entire row. -/
theorem fourth_row (i : ι) : ∑ j, fourth ρ (H i j) ≤ μ := by
  let E (j : ι) := H i j * (H i j)ᴴ
  have hD : square H i i = ∑ j, E j := by simp only [E, h.adjoint, square, blockMul]
  have hb : second ρ (square H i i) = ∑ j, ∑ k, (tau ρ (E j * E k)).re := by
    rw [second, h.square_adjoint, hD]
    simp only [Matrix.sum_mul, Matrix.mul_sum, tau_sum, Complex.re_sum]
    exact sum_comm
  refine le_trans ?_ (h.second_le i i)
  rw [hb]
  refine sum_le_sum fun j _ => ?_
  have hc (k : ι) (_ : k ∈ univ) : 0 ≤ (tau ρ (E j * E k)).re :=
    cross_nonneg h.positive (h.comm i j) (H i k)
  have ht := single_le_sum hc (mem_univ j)
  simpa only [fourth, second, E, conjTranspose_mul, conjTranspose_conjTranspose] using ht

theorem fourth_le (i j : ι) : fourth ρ (H i j) ≤ μ := by
  refine le_trans ?_ (h.fourth_row i)
  exact single_le_sum (f := fun k => fourth ρ (H i k))
    (fun k _ => fourth_nonneg h.positive _) (mem_univ j)

/-- This entrywise bound alone handles the exceptional dimension d = 2. -/
theorem entry_bound (a c e b k f : ι) : ‖tensor ρ H a c e b k f‖ ≤ μ := by
  have h₀ := triple_bound_fourth h.positive (h.comm a b) (square H c k) (H e f)
  rw [h.adjoint] at h₀
  unfold tensor
  linarith only [h₀, h.second_le c k, h.fourth_le f e, h.fourth_le a b]

theorem diagonal_product (c e : ι) :
    ‖tau ρ (square H c c * square H e e)‖ ≤ μ := by
  have h₀ := tau_bound h.positive (square H c c) (square H e e)
  rw [h.square_adjoint, h.square_adjoint] at h₀
  have hc := h.second_le c c
  have he := h.second_le e e
  rw [second, h.square_adjoint] at hc he
  linarith only [h₀, hc, he]

theorem mixed_diagonal_product (a e : ι) :
    (tau ρ ((H e e)ᴴ * H e e * square H a a)).re ≤ μ := by
  have h₀ := tau_bound h.positive ((H e e)ᴴ * H e e) (square H a a)
  have h' := (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) zero_le_two).trans h₀
  have ha := h.second_le a a
  have he := h.fourth_le e e
  simp only [second, fourth, conjTranspose_mul, h.adjoint, h.square_adjoint] at h' ha he ⊢
  linarith only [h', ha, he]

theorem transposition_row (a e : ι) :
    ∑ c, ‖tensor ρ H a c e c a e‖ ≤ μ := by
  have h₀ (c : ι) : 2 * ‖tensor ρ H a c e c a e‖ ≤
      second ρ (square H c a) +
        (tau ρ ((H e e)ᴴ * H e e * (H a c * H c a))).re := by
    simpa only [tensor, h.adjoint] using
      triple_bound h.positive (h.comm a c) (square H c a) (H e e)
  have hrow : ∑ c, second ρ (square H c a) = μ := by
    have hm := h.second_row a
    have hterm (c : ι) : second ρ (square H c a) = second ρ (square H a c) := by
      have hca : Commute ρ (square H c a) := by
        unfold square blockMul
        exact Commute.sum_right _ _ _ fun k _ => (h.comm c k).mul_right (h.comm k a)
      rw [second, second, h.square_adjoint, h.square_adjoint, tau_cycle hca]
    simpa only [hterm] using hm
  have hsum := sum_le_sum (s := univ) (fun c _ => h₀ c)
  rw [← Finset.mul_sum, sum_add_distrib, hrow, ← Complex.re_sum, ← tau_sum,
    ← Matrix.mul_sum] at hsum
  have hm := h.mixed_diagonal_product a e
  unfold square blockMul at hm
  linarith only [hsum, hm]

end BlockMoment

end

end QuantumSwitch.Accuracy.TwoSided.Tracial
