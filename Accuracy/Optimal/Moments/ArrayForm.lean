import Accuracy.Optimal.Moments.GeneratorBlock
import Accuracy.Optimal.Moments.CutMass

/-! # Quadratic forms of generator matrices with a memory -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open Matrix QIT Shared Lower Lower.Frame
open scoped Kronecker Matrix.Norms.L2Operator

variable {T I X : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype T]

theorem pair_bound {L : CMatrix T} {C : ℝ} (hc : 0 ≤ C)
    (hb : Bound (C^2) L) (v : T → ℂ) :
    ‖overlap v (L *ᵥ v)‖ ≤ C * weight v := by
  have h := overlap_le (le_refl (weight v)) (hb v)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc,mul_left_comm,
    Real.mul_self_sqrt (weight_nonneg _)] at h
  exact h

def entryBlock (L : CMatrix (I × T)) (i j : I) : CMatrix (T × X) :=
  (L.submatrix (Prod.mk i) (Prod.mk j)) ⊗ₖ (1 : CMatrix X)

theorem array_form (L : CMatrix (I × T)) (f : I → T × X → ℂ) :
    overlap (fun p : (I × T) × X => f p.1.1 (p.1.2,p.2))
      ((L ⊗ₖ (1 : CMatrix X)) *ᵥ fun p => f p.1.1 (p.1.2,p.2)) =
    ∑ i, ∑ j, overlap (f i) (entryBlock L i j *ᵥ f j) := by
  simp only [overlap,Matrix.mulVec,dotProduct,entryBlock,Matrix.kroneckerMap_apply,
    Matrix.submatrix_apply,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm

variable [DecidableEq I] [DecidableEq T]

theorem array_le (L : CMatrix (I × T)) (f : I → T × X → ℂ) :
    ‖∑ i, ∑ j, overlap (f i) (entryBlock L i j *ᵥ f j)‖ ≤ ‖L‖ * ∑ i, weight (f i) := by
  rw [← array_form]
  exact (pair_bound (norm_nonneg L) (Bound.of_norm L).tensor_right _).trans_eq
    (by simp only [weight,Fintype.sum_prod_type])

variable {k n : ℕ}

theorem principal_le (L : CMatrix (Data k × T)) (c : Bit) (f : Fin k → T × X → ℂ) :
    ‖∑ i, ∑ j, overlap (f i) (entryBlock L (c,i) (c,j) *ᵥ f j)‖ ≤ ‖L‖ * ∑ i, weight (f i) := by
  have h := array_le L (X := X) (fun i => if i.1 = c then f i.2 else 0)
  have hz (v : T × X → ℂ) : overlap 0 v = 0 := by simp [overlap]
  have hv (v : T × X → ℂ) : overlap v 0 = 0 := by simp [overlap]
  have hi (p : Prop) [Decidable p] (a b : T × X → ℂ) :
      overlap (if p then a else 0) b = if p then overlap a b else 0 := by
    split <;> simp [hz]
  simpa only [Fintype.sum_prod_type,apply_ite weight,weight_zero,apply_ite (Matrix.mulVec _),
    Matrix.mulVec_zero,hi,apply_ite (overlap _),hv,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using h

theorem basic_aligned [NeZero k] (c : Bit)
    (f : Fin k → Words n (Data k) × X → ℂ) :
    (∑ i, ∑ j, overlap (f i) (basic n X c c (i,j) *ᵥ f j)).re ≤
      (2*(k:ℝ)+n) * ∑ i, weight (f i) := by
  have hh : ‖aligned (Data k) n‖ ≤ 2*(k:ℝ) + n := by
    simpa [Data,Bit] using aligned_norm (Data k) n
  exact (Complex.re_le_norm _).trans <| (principal_le (aligned (Data k) n) c f).trans
    (mul_le_mul_of_nonneg_right hh (Finset.sum_nonneg fun i _ => weight_nonneg _))

theorem basic_reversed [NeZero k] (c : Bit)
    (f : Fin k → Words n (Data k) × X → ℂ) :
    -(∑ i, ∑ j, overlap (f i) (basic n X c c (j,i) *ᵥ f j)).re ≤
      (n:ℝ) * ∑ i, weight (f i) := by
  exact (neg_le_abs _).trans <| (Complex.abs_re_le_norm _).trans <|
    (principal_le (reversed (Data k) n) c f).trans (mul_le_mul_of_nonneg_right
      (reversed_norm (Data k) n) (Finset.sum_nonneg fun i _ => weight_nonneg _))

end QuantumSwitch.Accuracy.Optimal.Moments
