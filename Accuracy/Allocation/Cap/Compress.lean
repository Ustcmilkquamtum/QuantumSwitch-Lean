import Accuracy.Allocation.Transfer
import Accuracy.Allocation.Overlap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # The operator monotone cap x ↦ x/(1+x) -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Cap
open Score

variable {A : Type} [Fintype A] [DecidableEq A] {M N : CMatrix A}

def clip (M : CMatrix A) := 1 - (1+M)⁻¹

omit [Fintype A] in
theorem shifted (h : 0 ≤ M) : (1+M).PosDef := Matrix.PosDef.one.add_posSemidef h.posSemidef

theorem clip_mono (h : 0 ≤ M) (hle : M ≤ N) : clip M ≤ clip N := by
  have hu := (shifted h).isUnit
  have hv := (shifted (h.trans hle)).isUnit
  have hi := CStarAlgebra.inv_le_inv (a := hu.unit) (b := hv.unit)
    (shifted h).posSemidef.nonneg (add_le_add_right hle 1)
  rw [Matrix.coe_units_inv,Matrix.coe_units_inv,hu.unit_spec,hv.unit_spec] at hi
  exact sub_le_sub_left hi _

theorem clip_nonneg (h : 0 ≤ M) : 0 ≤ clip M := by
  simpa [clip] using clip_mono (le_refl (0 : CMatrix A)) h

theorem clip_one (h : 0 ≤ M) : clip M ≤ 1 :=
  sub_le_self _ (shifted h).inv.posSemidef.nonneg

theorem clip_eq (h : 0 ≤ M) : clip M = M * (1+M)⁻¹ := by
  have h₁ := Score.mul_inv (shifted h)
  rw [Matrix.add_mul,Matrix.one_mul] at h₁
  exact sub_eq_iff_eq_add'.mpr h₁.symm

theorem commute_inv (h : 0 ≤ M) : Commute M (1+M)⁻¹ := by
  have h₁ := Score.mul_inv (shifted h)
  have h₂ := Score.inv_mul (shifted h)
  rw [Matrix.add_mul,Matrix.one_mul] at h₁
  rw [Matrix.mul_add,Matrix.mul_one] at h₂
  exact add_left_cancel (h₁.trans h₂.symm)

theorem commute_clip (h : 0 ≤ M) : Commute M (clip M) :=
  (Commute.one_right _).sub_right (commute_inv h)

theorem clip_split (h : 0 ≤ M) : M = clip M + M * clip M := by
  conv_rhs => rhs; rw [clip,Matrix.mul_sub,Matrix.mul_one,← clip_eq h]
  rw [add_sub_cancel]

theorem clip_le (h : 0 ≤ M) : clip M ≤ M := by
  have ht := (commute_clip h).mul_nonneg h (clip_nonneg h)
  exact (le_add_of_nonneg_right ht).trans_eq (clip_split h).symm

theorem le_clip {b : ℝ} (h : 0 ≤ M) (hb : ‖M‖ ≤ b) : M ≤ (1+b) • clip M := by
  have ht := (CStarAlgebra.norm_le_iff_le_algebraMap M ((norm_nonneg _).trans hb) h).mp hb
  rw [Algebra.algebraMap_eq_smul_one] at ht
  have hc := mul_mono_left ht (clip_nonneg h) (commute_clip h) ((Commute.one_left _).smul_left b)
  rw [Matrix.smul_mul,Matrix.one_mul] at hc
  rw [add_smul,one_smul]
  exact le_trans (clip_split h).le (add_le_add_right hc _)

end QuantumSwitch.Accuracy.Allocation.Cap
