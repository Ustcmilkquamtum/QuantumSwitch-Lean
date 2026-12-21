import Accuracy.Optimal.Precision.PanelPositive
import Accuracy.Optimal.Precision.TestControl

/-! # An unconditional bound for one positive reference test -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (onA : Bool) (u : S.Evidence C a → ℂ)

def diagonalCell (x : Fin k) :=
  S.piece C a onA s e e 1 (columnUnit (x,x)) (columnUnit (x,x))

theorem diagonal_adj :
    (∑ x, S.diagonalCell C a e s onA x)ᴴ = ∑ x, S.diagonalCell C a e s onA x := by
  simp only [Matrix.conjTranspose_sum,diagonalCell,piece_adj,col_adj,Matrix.conjTranspose_one]

theorem diagonal_prod :
    (∑ x, S.diagonalCell C a e s onA x) * (∑ x, S.diagonalCell C a e s onA x) =
      ∑ x, S.diagonalCell C a e s onA x := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp only [diagonalCell,piece_mul,col_mul,ite_true,Matrix.one_mul]
  · intro y _ hy
    simp only [diagonalCell,piece_mul,col_mul,ite_eq_right (Ne.symm hy),piece_zero₂]

theorem grpREF_small :
    testReal (S.grpREF C a onA s e 1) u ≤ k * weight u := by
  let M := fun y => S.piece C a onA s e e 1 (columnUnit (0,y)) (columnUnit (0,y))
  have hh (y z) : (M y)ᴴ * M z =
      S.piece C a onA s e e 1 (columnUnit (y,z)) (columnUnit (y,z)) :=
    S.grpRef_cross C a e s onA 0 y z
  have he := testReal_gram M u
  simp only [hh] at he
  rw [grpREF,he]
  refine (weight_sum_le _ _).trans ?_
  rw [Finset.card_univ,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [weight_form,hh,← testReal_sum]
  exact testReal_bound (S.diagonal_adj C a e s onA) (S.diagonal_prod C a e s onA) _

theorem ref_small :
    testReal (S.rPanel C a onA s) u ≤ 2*k * weight u := by
  rw [rPanel_groups,testReal_sum]
  refine (Finset.sum_le_sum fun g _ => S.grpREF_small C a g s onA u).trans ?_
  simp [Bit,add_mul,two_mul]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
