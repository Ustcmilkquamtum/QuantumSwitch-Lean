import Accuracy.Optimal.Precision.Program.Dark

/-!
# The part of the helper loss not used by the star sector

At stage zero the raw X coordinate is fresh. This gives a positive
diagonal term on the input code.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

def surplus (k K : ℕ) (g : Bit) : CMatrix (Code k K) :=
  Matrix.diagonal (fun u => if u.2.1 = 0 ∧ u.2.2.1 = g then
    (((k:ℝ)⁻¹ * (1/12) : ℝ) : ℂ) else 0)

theorem surplus_pos (k K : ℕ) (g : Bit) : 0 ≤ surplus k K g := by
  apply Matrix.nonneg_iff_posSemidef.mpr
  rw [surplus,Matrix.posSemidef_diagonal_iff]
  intro u
  split
  · exact Complex.zero_le_real.mpr (by positivity)
  · exact le_rfl

theorem debit_zero (g : Bit) (hw : lengthSq w = 1) (i : Bit) (x y : Fin k) :
    (∑ t, debit g w (i,xy 0 x t) (i,xy 0 y t)) =
      if i = g ∧ x = y then (1/12:ℂ) else 0 := by
  by_cases hi : i = g
  · by_cases hx : x = y
    · simp [debit,move,xy,hi,hx,← Finset.mul_sum,sum_ray_one hw]
    · simp [debit,move,xy,hi,hx,Matrix.one_apply]
  · simp [debit,move,xy,hi]

theorem debit_one [NeZero k] (g : Bit) (w : Fin k → ℂ) (i : Bit) (x y : Fin k) :
    (k:ℂ)⁻¹ * (∑ t, debit g w (i,xy 1 x t) (i,xy 1 y t)) =
      if i = g then (1/12:ℂ) * ray w x y else 0 := by
  by_cases hi : i = g
  · simp [debit,move,xy,hi,← mul_assoc,NeZero.ne k]
  · simp [debit,move,xy,hi]

theorem rebate [NeZero k] (F : Frames k K) (g : Bit) (hw : lengthSq w = 1) :
    pull (coreB F) (alter (debit g w) (coreB F)) = bonus K g w + surplus k K g := by
  ext ⟨a,r,i,x⟩ ⟨b,s,j,y⟩
  rw [dark_local,Matrix.add_apply,bonus,Matrix.of_apply,surplus,Matrix.diagonal_apply]
  by_cases he : a = b ∧ r = s ∧ i = j
  · obtain ⟨rfl,rfl,rfl⟩ := he
    fin_cases r
    · simp [debit_zero g hw,coeff,ite_and,mul_ite]
      split_ifs <;> ring
    · simp [debit_one,coeff,conj_bell,bell_sq,mul_ite]
      split_ifs <;> ring
  · rw [ite_eq_right he]
    split_ifs <;> grind

theorem core_bound [NeZero k] (F : Frames k K) (g : Bit) (hw : lengthSq w = 1) :
    let A := freshCore F (F.U.val * groupShift g w (1/13))
    pull A A - pull A (alter (debit g w) A) ≤ 1 := by
  dsimp only
  rw [fresh_pull F g hw,altered,rebate F g hw]
  have hh := sub_le_self (1 : CMatrix (Code k K)) (surplus_pos k K g)
  refine le_trans (le_of_eq ?_) hh
  abel


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
