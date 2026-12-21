import Accuracy.Optimal.Sectors.Quadratic
import Accuracy.Optimal.Sectors.CountMoment
import Accuracy.Optimal.Sectors.Rows

/-! # All six spectral families commute on the same coefficient space -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
theorem lift_commute {M D : CMatrix H} (h : Commute M D) (X : Register) :
    Commute (liftOp X M) (liftOp X D) := by
  unfold Commute SemiconjBy
  rw [← lift_mul,← lift_mul,h.eq]

variable (u : Axes k) (L : Layers) (n : ℕ) (X : Register)

theorem number_row (h : ℕ) :
    Commute (number u L n X) (rowAbove L k n h X) :=
  lift_commute (separated (oversized L k h) (occupation (u.rep n))).symm X

theorem number_square (s : Bool) (a b : Bit) :
    Commute (number u L n X) (quadratic (mix u L n) X s a b) := by
  apply lift_commute
  apply square_commute
  cases s
  · exact occupation_commutes _
  exact fun i j => (separated ((L.rep (Data k)).unit i j) (occupation (u.rep n))).symm

theorem row_square (h : ℕ) (s : Bool) (a b : Bit) :
    Commute (rowAbove L k n h X) (quadratic (mix u L n) X s a b) := by
  apply lift_commute
  apply square_commute
  intro i j
  cases s
  · exact separated _ ((u.rep n).unit i j)
  let B := (1 : CMatrix (Tape k n))
  change Commute (oversized L k h ⊗ₖ B) (((L.rep (Data k)).unit i j) ⊗ₖ B)
  unfold Commute SemiconjBy
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,(oversized_frame L k h i j).eq]

theorem row_row (k : ℕ) (h r : ℕ) :
    Commute (rowAbove L k n h X) (rowAbove L k n r X) := by
  apply lift_commute
  unfold Commute SemiconjBy
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,(oversized_commute L k h r).eq]

theorem quadratic_commute (C : Couple k H) (s d : Bool)
    {a b i j : Bit} (hab : a ≠ b) (hij : i ≠ j) :
    Commute (quadratic C X s a b) (quadratic C X d i j) := by
  apply lift_commute
  by_cases hs : d = s
  · subst d
    have hi : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
      fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> first | decide | contradiction
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Commute.refl _
    exact orientation_commutes _ _ _
  have he : d = !s := by cases d <;> cases s <;> simp_all
  rw [he]
  exact cross_commutes _ _ _ _ _ _

/-- A and B are the group labels in a quadratic block. A block with the
opposite orientation represents the primed generator. -/
inductive Cutoff where
  | count (r : ℝ)
  | row (h : ℕ)
  | block (s : Bool) (a b : Bit) (different : a ≠ b) (r : ℝ)

def project : Cutoff → CMatrix (X × Cloud L k n)
  | .count r => high (number u L n X) r
  | .row h => rowAbove L k n h X
  | .block s a b _ r => high (quadratic (mix u L n) X s a b) r

theorem project_orthogonal (p : Cutoff) : IsStarProjection (project u L n X p) := by
  cases p with
  | count => exact high_project _ _
  | row => exact row_project _ _ _ _ _
  | block => exact high_project _ _

theorem commute (p r : Cutoff) : Commute (project u L n X p) (project u L n X r) := by
  cases p <;> cases r <;> simp only [project]
  · exact high_commute (Commute.refl _) _ _
  · exact (number_row _ _ _ _ _).cfc_real _
  · exact high_commute (number_square _ _ _ _ _ _ _) _ _
  · exact ((number_row _ _ _ _ _).cfc_real _).symm
  · exact row_row _ _ _ _ _ _
  · exact ((row_square _ _ _ _ _ _ _ _).symm.cfc_real _).symm
  · exact (high_commute (number_square _ _ _ _ _ _ _) _ _).symm
  · exact (row_square _ _ _ _ _ _ _ _).symm.cfc_real _
  · apply high_commute
    apply quadratic_commute <;> assumption

end QuantumSwitch.Accuracy.Optimal.Sectors
