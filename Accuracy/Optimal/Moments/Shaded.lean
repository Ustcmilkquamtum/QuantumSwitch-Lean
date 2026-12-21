import Accuracy.Optimal.Moments.AtCut

/-! # Contractions on record counts for an arbitrary cut -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

namespace Axes
variable (u : Axes k)
omit [NeZero k]

theorem shade_sum (s : ℝ) :
    u.shade n s = ∑ t : Finset (Fin n), (Real.exp s ^t.card) • ((u.cut t)ᴴ*u.cut t) := by
  have he : strengthChange u.select s =
      (Real.exp s:ℂ) • u.select + (1-u.select) := by
    rw [strengthChange,sub_smul,one_smul,Complex.coe_smul]
    abel
  rw [shade,he,← cut_total]
  simp only [← Complex.ofReal_pow,Complex.coe_smul]

theorem shade_mono {s : ℝ} (hs : s ≤ 0) : u.shade n s ≤ 1 := by
  rw [← u.shade_zero (n := n),shade_sum,shade_sum]
  exact Finset.sum_le_sum fun _ _ => smul_le_smul_of_nonneg_right
    (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hs) _)
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg

theorem shade_bound {s : ℝ} (hs : s ≤ 0) (n : ℕ) : Bound 1 (u.shade n s) := by
  intro v
  rw [← energy_gram,u.shade_adj,u.shade_add,one_mul]
  exact (energy_mono (u.shade_mono (add_nonpos hs hs)) v).trans_eq (energy_one _)

theorem shade_intertwine (L : Layers) (n : ℕ) (s : ℝ) (b : Bool) (g : CMatrix (Data k)) :
    Commute ((1 : CMatrix (L.Space (Data k))) ⊗ₖ u.shade n s)
      (((mix u L n).side b).act g) := by
  cases b
  · change Commute _ ((1 : CMatrix (L.Space (Data k))) ⊗ₖ (u.rep n).act g)
    unfold Commute SemiconjBy
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,(u.shade_comm s g).eq]
  exact (separated (L.action g) (u.shade n s)).symm

end Axes

end QuantumSwitch.Accuracy.Optimal.Moments
