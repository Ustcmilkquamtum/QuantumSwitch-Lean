import Accuracy.Optimal.Program.Step

/-! # A pointwise inequality before averaging over the common frame -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Precision
variable {k R : ℕ} [NeZero k] {g : Bit} {w : Fin k → ℂ} {ρ : ℝ}
open Precision.Program
variable (H : Bank k 0)

theorem Reach.paid {n : ℕ} {b : Functional k R}
    (hr : k ≤ R) (hw : lengthSq w = 1) (g : Bit)
    (hp : 0 < ρ) (hl : ρ ≤ 1) (U : Basis k)
    (h : Reach k R ρ (U.val * groupShift g w (rate ρ)) n b) :
    b (value R g w) ≤ Real.exp (2*(1/4)*R) := by
  induction h with
  | start I y hy =>
    have h₀ : value R g w (Bank.origin k 0) ≤ Real.exp (2*(1/4)*R) • 1 :=
      origin ((NeZero.pos k).trans_le hr) hw.le (by norm_num) le_rfl g
    refine (Finset.sum_le_sum (fun i _ => energy_mono h₀ (y i))).trans ?_
    simp_rw [scalar_form,← Finset.mul_sum]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hy
  | next _ d ih => exact (d.local_bound hr hw g hp hl U).trans ih

variable {n : ℕ} {J : Type} [Fintype J]
  (D : J → Bank k 0) (f : (z : J) → CMatrix (Data k) → (D z).bundle R → ℂ)

def evaluate (F : CMatrix (Data k)) : Functional k R :=
  fun V => ∑ z, energy (V (D z)) (f z F)

def retired (j : J) (g : Bit) := (D j (bx 0 g)).alive.D

theorem pointwise (hr : k ≤ R) (hw : lengthSq w = 1) (g : Bit)
    (hp : 0 < ρ) (hl : ρ ≤ 1) (U : Basis k)
    (h : ∀ F, Reach k R ρ F n (evaluate D f F)) :
    ∑ z, groupPenalty R (1/4) (retired D z g) w *
      weight (f z (U.val * groupShift g w (rate ρ))) ≤ Real.exp (2*(1/4)*R) := by
  refine le_trans ?_ ((h _).paid hr hw g hp hl U)
  apply Finset.sum_le_sum
  intro z _
  rw [← scalar_form]
  exact energy_mono (lower ((NeZero.pos k).trans_le hr) hw.le (by norm_num) le_rfl (D z)) _

end QuantumSwitch.Accuracy.Optimal.Program
