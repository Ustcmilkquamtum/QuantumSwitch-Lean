import Accuracy.Optimal.Shared.ProgramTilt
import Accuracy.Optimal.Precision.RouteValid

/-!
# A single raw X memory

Only the B-X pool of group g carries a nontrivial matrix weight.
The scalar factor remembers the discarded directions with multiplicity.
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

def cell (K R : ℕ) (g : Bit) (w : Fin k → ℂ) (η : ℝ) : Bank.Cost k K R
  | .inr (some j),P =>
    if j = g then Real.exp (2*η*R) • P.rawValue R w η else 1
  | .inr none,_ => 1
  | .inl _,_ => 1

theorem cell_other {i : Key K} (hi : i ≠ bx K g) (P : Pool k) :
    cell K R g w η i P = 1 := by
  rcases i with _|(_|j)
  · rfl
  · rfl
  · have h : j ≠ g := fun e => hi (e ▸ rfl)
    rw [cell]
    erw [ite_eq_right h]

theorem cell_self (P : Pool k) :
    cell K R g w η (bx K g) P = Real.exp (2*η*R) • P.rawValue R w η := by
  simp only [bx,cell]
  erw [ite_eq_left trivial]

theorem cell_lower (hr : 0 < R) (hw : lengthSq w ≤ 1)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) (i : Key K) (P : Pool k) :
    1 ≤ cell K R g w η i P := by
  by_cases hi : i = bx K g
  · subst i
    rw [cell_self]
    have he := smul_le_smul_of_nonneg_left (P.rawValue_lower hr hw ha hb)
      (Real.exp_pos (2*η*R)).le
    rw [smul_smul,← Real.exp_add,show 2*η*R + -2*η*R = 0 by ring,Real.exp_zero,one_smul] at he
    exact he
  · exact (cell_other hi P).symm.le

def penalty (R : ℕ) (g : Bit) (w : Fin k → ℂ) (η : ℝ) (D : Bank k K) :=
  groupPenalty R η (D (bx K g)).alive.D w

def budget (R : ℕ) (g : Bit) (w : Fin k → ℂ) (η : ℝ) : BankValue k K R :=
  fun D => penalty R g w η D • D.potential (cell K R g w η)

theorem lower (hr : 0 < R) (hw : lengthSq w ≤ 1)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) (D : Bank k K) :
    penalty R g w η D • (1 : CMatrix (D.bundle R)) ≤ budget R g w η D :=
  smul_le_smul_of_nonneg_left (D.potential_lower (fun i =>
    cell_lower hr hw ha hb i _)) (Real.exp_pos _).le

theorem positive (hr : 0 < R) (hw : lengthSq w ≤ 1)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) (D : Bank k K) :
    0 ≤ budget R g w η D :=
  (smul_nonneg (Real.exp_pos _).le zero_le_one).trans (lower hr hw ha hb D)


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
