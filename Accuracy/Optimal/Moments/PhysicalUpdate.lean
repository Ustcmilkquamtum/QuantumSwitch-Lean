import Accuracy.Optimal.Moments.Ends
import Accuracy.Optimal.Moments.TwoSided

/-! # All four costs on the physical isometry -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def wholeCost (k : ℕ) (ℓ : ℝ) (z : ℂ) := 6*‖z‖*(k*ℓ)
def bellCost (k : ℕ) (z : ℂ) := 2*‖z‖*k
def edgeCost (k : ℕ) (ℓ A : ℝ) (z : ℂ) := 2*‖z‖*(Real.sqrt (A/k)*(k*ℓ))
def pullCost (k : ℕ) (ℓ A r : ℝ) (z : ℂ) := 2*‖z‖*(Real.sqrt ((A*r)^2/k)*(k*ℓ))

namespace Slot
variable (S : Slot k X Y) (u : Axes k) (C : Couple k H)

def oldMarks (c e : Bit) (z : ℂ) := both z (S.crossD C c e) (S.crossD C e c)
def newMark (c e : Bit) (z : ℂ) := both z (S.crossC u C c e) (S.crossC u C e c)
def newBoth (c e : Bit) (z : ℂ) :=
  both z (S.localTerm (H := H) u c e) (S.localTerm u e c)

def nextOp (c e : Bit) (z : ℂ) : Op H S.FrontReg S.FrontReg :=
  liftOp S.FrontReg (C.balanced c e z) +
    (S.oldMarks C c e z + (S.newMark u C c e z + S.newBoth u c e z))

theorem next_adj (c e : Bit) (z : ℂ) : (S.nextOp u C c e z)ᴴ = S.nextOp u C c e z := by
  rw [nextOp,Matrix.conjTranspose_add,lift_adj (X := S.FrontReg),C.balanced_adj]
  simp only [Matrix.conjTranspose_add,oldMarks,newMark,newBoth,
    both_adj (S.crossD_adj C c e),both_adj (S.crossC_adj u C c e),
    both_adj (S.localTerm_adj (H := H) u c e)]

variable {S} {A r : ℝ}

theorem update (hl : 1 ≤ ℓ) (ha : 0 ≤ A) (hL : S.Isometric) (h : S.Local A r)
    {c e : Bit} (hne : c ≠ e) (z : ℂ) :
    Update (C.alphabet hl) (X := X) (Y := S.FrontReg) S.pre (u.markProj S.Wire)
      (S.oldMarks C c e z) (S.newMark u C c e z) (S.newBoth u c e z)
      (wholeCost k ℓ z) (bellCost k z) (edgeCost k ℓ A z) (pullCost k ℓ A r z) := by
  have h₁ := S.crossD_cost C hl c e
  have h₂ := S.crossD_cost C hl e c
  have h₃ := S.crossC_cost u C hl c e
  have h₄ := S.crossC_cost u C hl e c
  rw [price_cross _ _ hne] at h₁ h₃
  rw [price_cross _ _ (Ne.symm hne)] at h₂ h₄
  have h₅ := (S.localTerm_cost u C hl c e).both (S.localTerm_cost u C hl e c) z
  have hj := both_adj (S.crossD_adj C c e) z
  refine ⟨hL.1,u.mark_adj _,both_comm (S.crossD_comm u C c e) (S.crossD_comm u C e c) z,
    (S.crossC_supported u C c e).both (S.crossC_supported u C e c) z,
    (S.localTerm_supported u c e).both (S.localTerm_supported u e c) z,
    hj,?_,(h₁.both h₂ z).enlarge ?_,h₅,?_,?_,?_,?_⟩
  · simp only [oldMarks,newMark,newBoth,Matrix.conjTranspose_add,hj,
      both_adj (S.crossC_adj u C c e),both_adj (S.localTerm_adj (H := H) u c e)]
  · unfold wholeCost
    linarith only [show 0 ≤ ‖z‖*(k*ℓ) from mul_nonneg (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hl))]
  · apply ((h₁.both h₂ z).plus ((h₃.both h₄ z).plus h₅)).enlarge
    unfold wholeCost
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ ‖z‖*k by positivity)]
  · rw [oldMarks,both_right]
    have ht := hit_cost C hl h c e ha
    have ht' := hit_cost C hl h e c ha
    rw [price_cross _ _ hne] at ht
    rw [price_cross _ _ (Ne.symm hne)] at ht'
    exact ht.both ht' z
  · rw [oldMarks,both_left,both_right]
    have ht := pull_cost C hl h hne
    have ht' := pull_cost C hl h (Ne.symm hne)
    rw [price_cross _ _ hne] at ht
    rw [price_cross _ _ (Ne.symm hne)] at ht'
    exact ht.both ht' z
  rw [newMark,both_left,both_right,S.crossC_cancel u C hne h.test,
    S.crossC_cancel u C (Ne.symm hne) h.test,both,smul_zero,smul_zero,zero_add]

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
