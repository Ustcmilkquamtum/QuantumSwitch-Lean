import Accuracy.Allocation.Site

/-!
# Normalized Bell transfers

The unweighted transfers are matrix units on the color of the
normalized pair. The actual transfer has an inverse square root on
both sides, on the selected letter alone.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def cup (I : Type) [Fintype I] [DecidableEq I] (c d : Color) (i : Fin m) :=
  (Fintype.card (Pair I) : ℂ)⁻¹ • unnormalized I c d i

def onWord (i : Fin m) (A : CMatrix (Letter I)) :=
  (1 : CMatrix (Pair I)) ⊗ₖ atSite i A

def undo (Z : CMatrix (Pair I)) (i : Fin m) := onWord i (L Z)⁻¹

theorem cup_adjoint (c d : Color) (i : Fin m) : (cup I c d i)ᴴ = cup I d c i := by
  rw [cup,cup,Matrix.conjTranspose_smul,raw_star]
  simp

theorem cup_mul [Nonempty I] (c d e : Color) (i : Fin m) :
    cup I c d i * cup I d e i = cup I c e i := by
  have hn : (Fintype.card (Pair I) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cup,cup,cup,Matrix.smul_mul,Matrix.mul_smul,raw_mul,inv_smul_smul₀ hn]

theorem cup_nonneg [Nonempty I] (c : Color) (i : Fin m) : 0 ≤ cup I c c i := by
  have h := (posSemidef_self_mul_conjTranspose (cup I c c i)).nonneg
  rwa [cup_adjoint,cup_mul] at h

theorem undo_adjoint (Z : CMatrix (Pair I)) (i : Fin m) : (undo Z i)ᴴ = undo Z i := by
  rw [undo,onWord,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,atSite_star,
    L_inv_adjoint]

theorem undo_square {Z : CMatrix (Pair I)} (hz : ‖Z‖ ≤ 1/2) (i : Fin m) :
    undo Z i * undo Z i ≤ (2 : ℝ) • (1 : CMatrix (Record I m)) := by
  have hs := site_mono (show (0:CMatrix (Letter I)) ≤ 1 from zero_le_one) (L_inv_bound hz) i
  rw [site_real,site_self,power_one] at hs
  have hw := kron_mono_right (show (0:CMatrix (Pair I)) ≤ 1 from zero_le_one) hs
  rw [Matrix.kronecker_smul,Matrix.one_kronecker_one] at hw
  rw [undo,onWord,← Matrix.mul_kronecker_mul,Matrix.one_mul,atSite_mul]
  exact hw

theorem component_eq (Z : CMatrix (Pair I)) (c d : Color) (i : Fin m) :
    component Z c d i = undo Z i * cup I c d i * undo Z i := by
  apply by_cells
  intro a b
  rw [undo,onWord,cell_right,cell_left,cup,cell_smul,cell_raw,
    Matrix.mul_smul,Matrix.smul_mul,atSite_mul,atSite_mul]
  ext x y
  simp [component,cell,atSite,Matrix.sum_apply,Matrix.single_apply,ite_and,ite_mul]

theorem component_star (Z : CMatrix (Pair I)) (c d : Color) (i : Fin m) :
    (component Z c d i)ᴴ = component Z d c i := by
  rw [component_eq,component_eq,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    undo_adjoint,cup_adjoint,Matrix.mul_assoc]

theorem component_nonneg [Nonempty I] (Z : CMatrix (Pair I)) (c : Color) (i : Fin m) :
    0 ≤ component Z c c i := by
  have h := (cup_nonneg (I := I) c i).posSemidef.mul_mul_conjTranspose_same (undo Z i)
  rw [component_eq]
  rwa [undo_adjoint,← Matrix.nonneg_iff_posSemidef] at h

theorem over_nonneg [Nonempty I] (Z : CMatrix (Pair I)) (c : Color) (s : Finset (Fin m)) :
    0 ≤ over Z c c s := Finset.sum_nonneg fun _ _ => component_nonneg _ _ _

theorem over_adjoint (Z : CMatrix (Pair I)) (c d : Color) (s : Finset (Fin m)) :
    (over Z c d s)ᴴ = over Z d c s := by
  rw [over,Matrix.conjTranspose_sum,over]
  exact Finset.sum_congr rfl fun _ _ => component_star _ _ _ _

end QuantumSwitch.Accuracy.Allocation
