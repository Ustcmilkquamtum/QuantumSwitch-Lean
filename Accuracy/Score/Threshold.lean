import Accuracy.Score.Powers
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! # Spectral cutoff for the private Bell score -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {A : Type} [Fintype A] [DecidableEq A]

def above (α t : ℝ) : ℝ := if α < t then 1 else 0
def high (α : ℝ) (N : CMatrix A) : CMatrix A := cfc (above α) N
def low (α : ℝ) (N : CMatrix A) : CMatrix A := 1 - high α N

theorem above_cont (α : ℝ) (N : CMatrix A) :
    ContinuousOn (above α) (spectrum ℝ N) :=
  N.finite_real_spectrum.continuousOn _

theorem high_adjoint (α : ℝ) (N : CMatrix A) :
    (high α N)ᴴ = high α N := cfc_predicate (above α) N

theorem low_adjoint (α : ℝ) (N : CMatrix A) :
    (low α N)ᴴ = low α N := by
  rw [low, conjTranspose_sub, high_adjoint, conjTranspose_one]

theorem high_square (α : ℝ) (N : CMatrix A) :
    high α N * high α N = high α N := by
  rw [high, ← cfc_mul _ _ _ (above_cont _ _) (above_cont _ _)]
  apply cfc_congr
  intro t _
  simp [above]

theorem low_square (α : ℝ) (N : CMatrix A) :
    low α N * low α N = low α N := by
  rw [low, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, high_square,
    sub_self, sub_zero]

theorem high_nonneg (α : ℝ) (N : CMatrix A) : 0 ≤ high α N := by
  simpa [high_adjoint, high_square] using
    (posSemidef_conjTranspose_mul_self (high α N)).nonneg

theorem low_nonneg (α : ℝ) (N : CMatrix A) : 0 ≤ low α N := by
  simpa [low_adjoint, low_square] using
    (posSemidef_conjTranspose_mul_self (low α N)).nonneg

theorem high_le (α : ℝ) (N : CMatrix A) : high α N ≤ 1 :=
  sub_nonneg.mp (low_nonneg α N)

theorem low_le (α : ℝ) (N : CMatrix A) : low α N ≤ 1 :=
  sub_le_self _ (high_nonneg α N)

theorem high_commute (α : ℝ) {N X : CMatrix A} (h : Commute N X) :
    Commute (high α N) X := h.cfc_real _

theorem low_commute (α : ℝ) {N X : CMatrix A} (h : Commute N X) :
    Commute (low α N) X := (Commute.one_left _).sub_left (high_commute α h)

theorem high_bound (α : ℝ) {N : CMatrix A} (hn : 0 ≤ N) :
    α • high α N ≤ N := by
  have hh : IsSelfAdjoint N := IsSelfAdjoint.of_nonneg hn
  have h := cfc_mono (a := N) (f := fun x => α * above α x) (g := fun x => x)
    (fun x hx => by
      have hx' := spectrum_nonneg_of_nonneg hn hx
      unfold above
      split <;> linarith) (N.finite_real_spectrum.continuousOn _)
  rwa [cfc_const_mul _ _ _ (above_cont _ _), cfc_id' ℝ N hh] at h

theorem low_bound (α : ℝ) {N : CMatrix A} (hn : 0 ≤ N) :
    low α N * N ≤ α • low α N := by
  have hh : IsSelfAdjoint N := IsSelfAdjoint.of_nonneg hn
  have h := cfc_mono (a := N) (f := fun x => (1 - above α x) * x)
    (g := fun x => α * (1 - above α x))
    (fun x _ => by unfold above; split <;> linarith)
    (N.finite_real_spectrum.continuousOn _) (N.finite_real_spectrum.continuousOn _)
  rw [cfc_mul (fun x => 1 - above α x) (fun x => x) _ (N.finite_real_spectrum.continuousOn _),
    cfc_const_mul _ _ _ (N.finite_real_spectrum.continuousOn _),
    cfc_sub (fun _ => 1) (above α) _ continuousOn_const (above_cont _ _),
    cfc_const_one ℝ N hh, cfc_id' ℝ N hh] at h
  exact h

end QuantumSwitch.Accuracy.Score
