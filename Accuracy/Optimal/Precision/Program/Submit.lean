import Accuracy.Optimal.Precision.Program.Penalty

/-! # Pulling back the weighted potential across a B-X retirement -/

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

variable [NeZero k]

theorem submit_other (D : Bank k K) (hr : 0 < R) {i : Key K} (hi : i ≠ bx K g) :
    ∑ o : D.Outcome R i, Iso.back (D.submit i o) (budget R g w η (D.change i o)) =
      (D i).active (shrinks i) ⊗ₖ budget R g w η D := by
  have hp (o : D.Outcome R i) : penalty R g w η (D.change i o) = penalty R g w η D := by
    rw [penalty,Bank.change_elsewhere _ _ _ (Ne.symm hi),penalty]
  simp only [budget,hp,Iso.back_scale,← Finset.smul_sum,Matrix.kronecker_smul]
  congr 1
  refine D.submit_eq i (cell K R g w η) _ ?_
  simp only [cell_other hi,Iso.back]
  refine Eq.trans ?_ ((D i).submit_complete hr (shrinks i))
  refine Finset.sum_congr rfl fun o _ => ?_
  erw [Matrix.mul_one]

theorem submit_cell (P : Pool k) (hr : k ≤ R) (hw : lengthSq w ≤ 1)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ o : P.Outcome R, (P.cubature R).loss w η o •
      Iso.back (P.submit false o) (cell K R g w η (bx K g) (P.next o)) ≤
        damp w η ⊗ₖ cell K R g w η (bx K g) P := by
  have hh := smul_le_smul_of_nonneg_left (P.submit_rawValue hr hw ha hb)
    (Real.exp_pos (2*η*R)).le
  simp only [cell_self]
  change (∑ o : P.Outcome R, (P.cubature R).loss w η o •
    Iso.back (P.submit false o) (Real.exp (2*η*R) • (P.next o).rawValue R w η)) ≤
    damp w η ⊗ₖ (Real.exp (2*η*R) • P.rawValue R w η)
  simp only [Iso.back_scale,smul_comm _ (Real.exp (2*η*R)),← Finset.smul_sum,
    Matrix.kronecker_smul]
  exact hh

theorem submit_target (D : Bank k K) (g : Bit) (hr : k ≤ R) (hw : lengthSq w ≤ 1)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ o : D.Outcome R (bx K g), Iso.back (D.submit (bx K g) o)
      (budget R g w η (D.change (bx K g) o)) ≤ damp w η ⊗ₖ budget R g w η D := by
  have hR := (NeZero.pos k).trans_le hr
  have hh := D.submit_le (bx K g) (cell K R g w η) (damp w η)
    (((D (bx K g)).cubature R).loss w η)
    (fun j => zero_le_one.trans (cell_lower hR hw ha hb j _))
    (submit_cell (g := g) (K := K) (D (bx K g)) hr hw ha hb)
  simp only [budget,next_penalty,Iso.back_scale,mul_smul,
    ← Finset.smul_sum,Matrix.kronecker_smul]
  exact smul_le_smul_of_nonneg_left hh (Real.exp_pos _).le


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
