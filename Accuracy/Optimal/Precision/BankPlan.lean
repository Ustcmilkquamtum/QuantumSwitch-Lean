import Accuracy.Optimal.Precision.Intersection
import Accuracy.Optimal.Precision.Instrument

/-!
# Selecting the calibration from the previous history

A surviving X direction belongs to both A group spaces and is
orthogonal to the conjugate of every earlier raw B retirement.
The Y cut uses just the two A group spaces. All four memory keys
remain distinct at a diagonal tag.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Shared
open scoped MatrixOrder ComplexOrder Kronecker

variable {q R : ℕ} {c B : ℝ}

namespace Survivor

def barred (S : Survivor k) : CMatrix (Fin k) := S.Qᵀ

theorem barred_proj (S : Survivor k) : IsStarProjection S.barred := by
  constructor
  · change S.Qᵀ * S.Qᵀ = S.Qᵀ
    rw [← Matrix.transpose_mul,S.proj.isIdempotentElem.eq]
  · change S.Qᵀᴴ = S.Qᵀ
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      show S.Qᴴ = S.Q from S.proj.isSelfAdjoint]

theorem barred_loss (S : Survivor k) : (1-S.barred).rank ≤ S.count := by
  have he : 1 - S.barred = (1 - S.Q)ᵀ := by rw [Matrix.transpose_sub,Matrix.transpose_one]; rfl
  rw [he,Matrix.rank_transpose]
  exact S.rank_loss

theorem count_le (P : Pool k) (h : P.cost R ≤ q) : P.alive.count * R ≤ q :=
  le_trans (Nat.le_add_left _ P.n) h

end Survivor

namespace Bank

variable (D : Bank k K)

def bothA (a : Fin K) (b : Bit) :=
  Cut.meet (D (.inl (a,0,b))).alive.proj (D (.inl (a,1,b))).alive.proj

def bothB :=
  Cut.meet (D (bx K 0)).alive.barred_proj (D (bx K 1)).alive.barred_proj

def allX (a : Fin K) := Cut.meet (D.bothA a 0).projection D.bothB.projection

abbrev Px (a : Fin K) := (D.allX a).value
abbrev Py (a : Fin K) := (D.bothA a 1).value
abbrev By := (D (byKey K)).alive.Q

theorem bothA_mul (a : Fin K) (b j : Bit) :
    (D (.inl (a,j,b))).alive.Q * (D.bothA a b).value = (D.bothA a b).value := by
  fin_cases j
  · exact (D.bothA _ _).left
  · exact (D.bothA _ _).right

theorem Px_a (a : Tag K) (j : Bit) :
    (D (aKey a j 0)).alive.Q * D.Px (angle a j) = D.Px (angle a j) := by
  have he := D.bothA_mul (angle a j) 0 j
  let P := D.allX (angle a j)
  have hx := congrArg ((D (aKey a j 0)).alive.Q * ·) P.left
  rw [← Matrix.mul_assoc,show (D (aKey a j 0)).alive.Q * (D.bothA (angle a j) 0).value =
    (D.bothA (angle a j) 0).value from he, P.left] at hx
  exact hx.symm

theorem Px_b (a : Fin K) (j : Bit) :
    (D (bx K j)).alive.barred * D.Px a = D.Px a := by
  have he : (D (bx K j)).alive.barred * D.bothB.value = D.bothB.value := by
    fin_cases j
    · exact D.bothB.left
    · exact D.bothB.right
  have hx := congrArg ((D (bx K j)).alive.barred * ·) (D.allX a).right
  rw [← Matrix.mul_assoc,he,(D.allX a).right] at hx
  exact hx.symm

theorem Py_a (a : Tag K) (j : Bit) :
    (D (aKey a j 1)).alive.Q * D.Py (angle a j) = D.Py (angle a j) :=
  D.bothA_mul _ _ _

theorem bothA_lost (h : D.charge R q q) (a : Fin K) (b : Bit) :
    (1 - (D.bothA a b).value).rank * R ≤ 2*q := by
  refine (Nat.mul_le_mul_right R (D.bothA a b).cost).trans ?_
  rw [Nat.add_mul,two_mul]
  exact Nat.add_le_add
    ((Nat.mul_le_mul_right _ (Survivor.rank_loss _)).trans (Survivor.count_le _ (h.1 _)))
    ((Nat.mul_le_mul_right _ (Survivor.rank_loss _)).trans (Survivor.count_le _ (h.1 _)))

theorem bothB_lost (h : D.charge R q q) :
    (1 - D.bothB.value).rank * R ≤ 2*q := by
  refine (Nat.mul_le_mul_right R D.bothB.cost).trans ?_
  rw [Nat.add_mul,two_mul]
  exact Nat.add_le_add
    ((Nat.mul_le_mul_right _ (Survivor.barred_loss _)).trans (Survivor.count_le _ (h.2 _)))
    ((Nat.mul_le_mul_right _ (Survivor.barred_loss _)).trans (Survivor.count_le _ (h.2 _)))

theorem Px_lost (h : D.charge R q q) (a : Fin K) : (1-D.Px a).rank * R ≤ 4*q := by
  refine (Nat.mul_le_mul_right R (D.allX a).cost).trans ?_
  rw [Nat.add_mul,show 4*q = 2*q+2*q by omega]
  exact Nat.add_le_add (D.bothA_lost h _ _) (D.bothB_lost h)

theorem By_lost (h : D.charge R q q) : (1-D.By).rank * R ≤ q :=
  (Nat.mul_le_mul_right R (D (byKey K)).alive.rank_loss).trans (Survivor.count_le _ (h.2 _))

end Bank

end QuantumSwitch.Accuracy.Optimal.Precision
