import Accuracy.Allocation.Bell

/-!
# Distinct erasure sites

Between two copies of the same normalized Bell projection, the test on
a different site costs the square of the inverse pair dimension. The
remaining operator at that site is the projection on a single color.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} {i j : Fin m}

def pin (I : Type) [Fintype I] [DecidableEq I] (c : Color) : CMatrix (Letter I) :=
  color I c * (color I c)ᴴ

theorem pin_sum (c : Color) :
    pin I c = ∑ x : Pair I, unit c c x x := by
  ext ⟨d,x⟩ ⟨e,y⟩
  by_cases hd : d = c <;> by_cases he : e = c <;>
    simp [pin,color,unit,Matrix.mul_apply,Matrix.sum_apply,Matrix.single_apply,
      hd,he,Ne.symm,ite_and,apply_ite,eq_comm]

theorem pin_le (c : Color) : pin I c ≤ 1 := by
  have h := (posSemidef_self_mul_conjTranspose (1 - pin I c)).nonneg
  have hp : (pin I c)ᴴ = pin I c := by simp [pin,Matrix.conjTranspose_mul]
  have hs : pin I c * pin I c = pin I c := by
    rw [pin,Matrix.mul_assoc,← Matrix.mul_assoc (color I c)ᴴ,color_iso,Matrix.one_mul]
  rwa [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hp,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,hs,sub_self,sub_zero,sub_nonneg] at h

theorem word_le (i : Fin m) (c : Color) : onWord i (pin I c) ≤ 1 := by
  have h := kron_mono_right (show (0:CMatrix (Pair I)) ≤ 1 from zero_le_one)
    (site_mono (show (0:CMatrix (Letter I)) ≤ 1 from zero_le_one) (pin_le c) i)
  rwa [site_self,power_one,Matrix.one_kronecker_one] at h

theorem word_comm (h : i ≠ j) (M N : CMatrix (Letter I)) :
    onWord i M * onWord j N = onWord j N * onWord i M := by
  rw [onWord,onWord,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,atSite_comm h]

theorem word_raw (h : i ≠ j) (M : CMatrix (Letter I)) (c d : Color) :
    onWord i M * unnormalized I c d j = unnormalized I c d j * onWord i M := by
  apply by_cells
  intro a b
  rw [onWord,cell_left,cell_right,cell_raw,atSite_comm h]

theorem word_cup (h : i ≠ j) (M : CMatrix (Letter I)) (c d : Color) :
    onWord i M * cup I c d j = cup I c d j * onWord i M := by
  rw [cup,Matrix.mul_smul,Matrix.smul_mul,word_raw h]

theorem raw_triple (h : i ≠ j) (c : Color) :
    unnormalized I c c i * unnormalized I c c j * unnormalized I c c i =
      unnormalized I c c i * onWord j (pin I c) := by
  apply by_cells
  intro a b
  rw [onWord,cell_right,cell_raw,pin_sum,← atSite_sum,Matrix.mul_sum,cell_mul]
  simp only [cell_mul,cell_raw,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [Matrix.mul_assoc,atSite_comm h.symm,← Matrix.mul_assoc,atSite_mul,unit_mul,
      ite_eq_left rfl]
  · intro y _ hy
    rw [Matrix.mul_assoc,atSite_comm h.symm,← Matrix.mul_assoc,atSite_mul,unit_mul,
      ite_eq_right (Ne.symm hy),atSite_zero,Matrix.zero_mul]
  · simp

theorem cup_triple [Nonempty I] (h : i ≠ j) (c : Color) :
    cup I c c i * cup I c c j * cup I c c i ≤ (dim I)⁻¹^2 • cup I c c i := by
  have hw : cup I c c i * onWord j (pin I c) ≤ cup I c c i := by
    have he : Commute (onWord j (pin I c)) (cup I c c i) := word_cup h.symm _ _ _
    simpa only [Matrix.mul_one] using mul_mono_right (word_le j c) (cup_nonneg c i)
      he (Commute.one_left _)
  have he : cup I c c i * cup I c c j * cup I c c i =
      (dim I)⁻¹^2 • (cup I c c i * onWord j (pin I c)) := by
    simp only [cup,Matrix.smul_mul,Matrix.mul_smul]
    rw [raw_triple h,← real_smul,Complex.ofReal_pow,Complex.ofReal_inv,
      show (dim I : ℂ) = (Fintype.card (Pair I) : ℂ) by simp [dim],sq,mul_smul]
  rw [he]
  exact smul_le_smul_of_nonneg_left hw (sq_nonneg _)

end QuantumSwitch.Accuracy.Allocation
