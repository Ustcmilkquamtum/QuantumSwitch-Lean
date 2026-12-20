import Accuracy.Lower.Frame.Coercive
import Accuracy.Lower.Frame.VisibleError

/-!
# Physical realization of a private metric

The off-diagonal block of the private Gram matrix is the reshuffling
of Z. Its operator norm at most one half implies the required uniform
inverse bound for the positive square root.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate

variable {k : ℕ}

def colour (v : Record k → ℂ) (b : Bit) : Pair k → ℂ := fun p => v (b,p)

theorem metric_hermitian (Z : CMatrix (Pair k)) : (rawMetric Z).IsHermitian := by
  ext ⟨a,x,i⟩ ⟨b,y,j⟩
  fin_cases a <;> fin_cases b <;> simp [rawMetric, eq_comm]

theorem metric_zero (Z : CMatrix (Pair k)) (v : Record k → ℂ) :
    colour (rawMetric Z *ᵥ v) 0 = colour v 0 + reshuffle Z *ᵥ colour v 1 := by
  funext p
  simp [colour,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    rawMetric,reshuffle,ite_mul]

theorem metric_one (Z : CMatrix (Pair k)) (v : Record k → ℂ) :
    colour (rawMetric Z *ᵥ v) 1 = (reshuffle Z)ᴴ *ᵥ colour v 0 + colour v 1 := by
  funext p
  simp [colour,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
    rawMetric,reshuffle,ite_mul]

theorem colour_overlap (u v : Record k → ℂ) :
    overlap u v = overlap (colour u 0) (colour v 0) + overlap (colour u 1) (colour v 1) := by
  rw [overlap,Fintype.sum_prod_type,Fin.sum_univ_two]
  rfl

theorem colour_weight (v : Record k → ℂ) :
    weight v = weight (colour v 0) + weight (colour v 1) := by
  rw [weight_prod,Fin.sum_univ_two]
  rfl

theorem metric_energy {Z : CMatrix (Pair k)} (hZ : Bound ((1/2:ℝ)^2) (reshuffle Z))
    (v : Record k → ℂ) :
    1/4 * weight v ≤ (overlap v (rawMetric Z *ᵥ v)).re := by
  let z := overlap (colour v 0) (reshuffle Z *ᵥ colour v 1)
  have h := (overlap_sq (colour v 0) (reshuffle Z *ᵥ colour v 1)).trans
    (mul_le_mul_of_nonneg_left (hZ (colour v 1)) (weight_nonneg _))
  have hh : ‖z‖ ≤ (weight (colour v 0) + weight (colour v 1)) / 4 := by
    apply le_of_sq_le_sq _ (div_nonneg (add_nonneg (weight_nonneg _) (weight_nonneg _))
      (by norm_num))
    exact h.trans (by nlinarith only [sq_nonneg (weight (colour v 0) - weight (colour v 1))])
  have hl := (abs_le.mp ((Complex.abs_re_le_norm z).trans hh)).1
  have he : overlap (colour v 1) ((reshuffle Z)ᴴ *ᵥ colour v 0) = conj z := by
    rw [adjoint_pair,Matrix.conjTranspose_conjTranspose,overlap_flip]
  rw [colour_overlap,metric_zero,metric_one,overlap_add_right,overlap_add_right,
    overlap_self,overlap_self,he,colour_weight]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.conj_re]
  unfold z at *
  linarith only [hl,weight_nonneg (colour v 0),weight_nonneg (colour v 1)]

theorem realise {Z : CMatrix (Pair k)} (h : Bound ((1/2:ℝ)^2) (reshuffle Z)) :
    ∃ G : Geometry k, G.Z = Z := by
  obtain ⟨hg,hi,hb⟩ := root_control (metric_hermitian Z) (metric_energy h)
  refine ⟨⟨Z,psdSqrt (rawMetric Z),(psdSqrt (rawMetric Z))⁻¹,hi,?_,?_,hb⟩,rfl⟩
  · intro c r s
    rw [hg]
    simp [rawMetric]
  · intro x y i j
    rw [hg]
    rfl

end QuantumSwitch.Accuracy.Lower.Frame
