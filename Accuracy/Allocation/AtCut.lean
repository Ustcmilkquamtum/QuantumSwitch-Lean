import Accuracy.Allocation.Prefix

/-! # Returning to the same physical state at the marked slot -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {A : Type} [Fintype A] {T : Register}

omit [Fintype A] in
theorem flipped_mul (X : Matrix A (Fin 2 × T) ℂ) : flipped X * (flipped X)ᴴ = X * Xᴴ := by
  ext p q
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Equiv.sum_comp ((Equiv.swap (0:Fin 2) 1).prodCongr (Equiv.refl T))
    (fun y => X p y * star (X q y))

theorem flipped_mass (X : Matrix A (Fin 2 × T) ℂ) : mass (flipped X) = mass X := by
  rw [mass,mass,flipped_mul]

theorem flipped_expect (M : CMatrix A) (X : Matrix A (Fin 2 × T) ℂ) :
    expect M (flipped X) = expect M X := by
  rw [expect,pair,Matrix.mul_assoc,flipped_mul,expect,pair,Matrix.mul_assoc]

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {H : History} {C : Layout I T} {Q : SlotsMap I T H} {Z : CMatrix (Pair I)}
  {M N : ℕ} {p ε : ℝ} {c : Color}

namespace PrefixTest
variable (P : PrefixTest Z c)

def energy (C : Layout I T) (Q : SlotsMap I T H) (b : Fin 2) :=
  ∑ j, expect (P.atCut H j) (inserted C Q b c j)

omit [Nonempty I] in
theorem replace_eq (hp : PhysicalProperties C Q Z M N p) (b : Fin 2) :
    P.energy C Q b = ∑ j, expect (averaged (P.atCut H j)) (replacement C Q b j) := by
  simp only [energy,atCut,expect,pair,← Complex.re_sum,hp.cut]

theorem cut (hε : 0 ≤ ε) (ht : Tests C Q Z N p ε 65536)
    (hp : PhysicalProperties C Q Z M N p) :
    |P.energy C Q 1 - P.energy C Q 0| ≤ 98304 * (N : ℝ) * Real.sqrt ε := by
  have hw := weighted_change
    (U := H.P I) (V := fun _ => Fin 2 × T)
    (M := fun j => averaged (P.atCut H j))
    (X := replacement C Q 0) (Y := replacement C Q 0)
    (X' := fun j => flipped (replacement C Q 1 j))
    (Y' := fun j => flipped (replacement C Q 1 j))
    (moment_pos I H) (P.atCut_avg_norm H) hε (Nat.cast_nonneg N)
    ht.replace ht.replace
    (by simp only [flipped_mass]; exact (hp.replacement 1).trans (by gcongr; norm_num))
    ((hp.replacement 0).trans (by gcongr; norm_num))
  rw [abs_sub_comm,P.replace_eq hp,P.replace_eq hp]
  simp only [expect,pair,Matrix.mul_assoc,flipped_mul] at hw ⊢
  exact hw

end PrefixTest
end QuantumSwitch.Accuracy.Allocation
