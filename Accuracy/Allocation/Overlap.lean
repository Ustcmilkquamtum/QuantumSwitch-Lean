import Accuracy.Allocation.Types
import Accuracy.Score.MatrixBounds
import Accuracy.Score.Order

/-!
# The private overlap matrix

A two-column Gram decomposition gives Γ ≥ I/2 even on the closed
operator-norm ball. The square root is invertible uniformly there.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score TwoSided

variable {I : Type} [Fintype I] [DecidableEq I] {Z : CMatrix (Pair I)}

def color (I : Type) [DecidableEq I] (c : Color) : Matrix (Letter I) (Pair I) ℂ :=
  Matrix.of fun p i => if (c,i) = p then 1 else 0

theorem color_iso (c : Color) : (color I c)ᴴ * color I c = 1 := by
  ext
  simp [color,Matrix.mul_apply,Matrix.one_apply,mul_ite]

theorem colors :
    color I 0 * (color I 0)ᴴ + color I 1 * (color I 1)ᴴ = 1 := by
  ext ⟨c,i⟩ ⟨d,j⟩
  fin_cases c <;> fin_cases d <;>
    simp [color,Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem color_entry (c d : Color) (Z : CMatrix (Pair I)) (p q : Letter I) :
    (color I c * Z * (color I d)ᴴ) p q =
      if p.1 = c ∧ q.1 = d then Z p.2 q.2 else 0 := by
  rcases p with ⟨i,x⟩
  rcases q with ⟨j,y⟩
  by_cases hi : i = c <;> by_cases hj : j = d <;>
    simp [color,Matrix.mul_apply,ite_mul,apply_ite,hi,hj,Ne.symm,eq_comm]

theorem Γ_expand (Z : CMatrix (Pair I)) :
    Γ Z = 1 + color I 0 * Z * (color I 1)ᴴ + color I 1 * Zᴴ * (color I 0)ᴴ := by
  ext ⟨c,i⟩ ⟨d,j⟩
  simp only [Matrix.add_apply,color_entry]
  fin_cases c <;> fin_cases d <;> simp [Γ,Matrix.one_apply]

theorem Γ_lower (hz : ‖Z‖ ≤ 1/2) : (1/2 : ℝ) • (1 : CMatrix (Letter I)) ≤ Γ Z := by
  let U := color I 0
  let V := color I 1
  let A := (2 : ℝ) • Z
  have ha : ‖Aᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose,show A = (2 : ℝ) • Z from rfl,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hp := (opNorm_le_one_iff_gram_le_one _).mp ha
  rw [Matrix.conjTranspose_conjTranspose] at hp
  have hb := add_nonneg (posSemidef_self_mul_conjTranspose (U * A + V)).nonneg
    ((sub_nonneg.mpr hp).posSemidef.mul_mul_conjTranspose_same U).nonneg
  have he :
      (U * A + V) * (U * A + V)ᴴ + U * (1 - A * Aᴴ) * Uᴴ =
        (2 : ℝ) • (Γ Z - (1/2 : ℝ) • (1 : CMatrix (Letter I))) := by
    rw [Γ_expand,smul_sub,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul,
      smul_add,smul_add,show (2:ℝ) • (1 : CMatrix (Letter I)) = 1+1 by
        rw [← one_smul ℝ (1 : CMatrix (Letter I)), ← add_smul]; norm_num]
    have hUV : U * Uᴴ + V * Vᴴ = 1 := colors
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.add_mul,Matrix.mul_add,
      Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    unfold A
    simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_assoc]
    change _ = (1+1+(2:ℝ) • (U * (Z * Vᴴ)) + (2:ℝ) • (V * (Zᴴ * Uᴴ))) - 1
    rw [← hUV]
    abel
  rw [he] at hb
  have hw := smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hb
  rw [smul_smul,show (1:ℝ)/2 * 2 = 1 by norm_num,one_smul] at hw
  exact sub_nonneg.mp hw

theorem Γ_pos (hz : ‖Z‖ ≤ 1/2) : (Γ Z).PosDef :=
  positive_definite (by norm_num) (Γ_lower hz)

theorem L_nonneg (Z : CMatrix (Pair I)) : 0 ≤ L Z := CFC.sqrt_nonneg _

theorem L_adjoint (Z : CMatrix (Pair I)) : (L Z)ᴴ = L Z :=
  (L_nonneg _).posSemidef.isHermitian

theorem L_square (hz : ‖Z‖ ≤ 1/2) : L Z * L Z = Γ Z :=
  CFC.sqrt_mul_sqrt_self _ (Γ_pos hz).posSemidef.nonneg

theorem L_pos (hz : ‖Z‖ ≤ 1/2) : (L Z).PosDef := by
  have h := (Γ_pos hz).isUnit
  rw [← L_square hz,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul] at h
  exact (L_nonneg _).posSemidef.posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right h))

theorem L_inv_adjoint (Z : CMatrix (Pair I)) : ((L Z)⁻¹)ᴴ = (L Z)⁻¹ := by
  rw [Matrix.conjTranspose_nonsing_inv,L_adjoint]

theorem L_inv_bound (hz : ‖Z‖ ≤ 1/2) :
    (L Z)⁻¹ * (L Z)⁻¹ ≤ (2 : ℝ) • (1 : CMatrix (Letter I)) := by
  have he : (L Z)⁻¹ * (L Z)⁻¹ = (Γ Z)⁻¹ := by
    rw [← L_square hz,Matrix.mul_inv_rev]
  rw [he]
  simpa using inv_bound (by norm_num) (Γ_lower hz)

end QuantumSwitch.Accuracy.Allocation
