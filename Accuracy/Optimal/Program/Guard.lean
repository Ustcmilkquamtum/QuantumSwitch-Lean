import Accuracy.Optimal.Program.Motion

/-! # Recover the retirement count from the physical chronology -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Precision
variable {k R n : ℕ} [NeZero k] {ρ : ℝ} {F : CMatrix (Data k)}

open scoped Classical

/-- The effect detecting a record whose consumed slots exceed n. -/
def excess (k R n : ℕ) : BankValue k 0 R :=
  fun H => if H.charge R 0 n then 0 else 1

omit [NeZero k] in
theorem later {H : Bank k 0} (h : H.charge R 0 n) : H.charge R 0 (n+1) :=
  ⟨h.1,fun i => Nat.le_succ_of_le (h.2 i)⟩

omit [NeZero k] in
theorem excess_here {H : Bank k 0} (h : H.charge R 0 n) : excess k R n H = 0 :=
  ite_eq_left h

theorem next_free {H : Bank k 0} (h : H.charge R 0 n) (j : Bit) :
    actual H j (excess k R (n+1)) = 0 := by
  apply Finset.sum_eq_zero
  intro o _
  have hu : (H.change (bx 0 j) o).charge R 0 (n+1) := H.change_charge_B h (some j) o
  rw [excess_here hu,Iso.back,Matrix.mul_zero,Matrix.zero_mul]

theorem copied_free {H : Bank k 0} (h : H.charge R 0 n) :
    copied H (excess k R (n+1)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [next_free h,Iso.back,Matrix.mul_zero,Matrix.zero_mul]

theorem eligible_free {H : Bank k 0} (h : H.charge R 0 n) :
    eligible H ρ F (excess k R (n+1)) = 0 := by
  simp [eligible,copied_free h,excess_here (later h),ordinary]

omit [NeZero k] in
theorem detect {X : Type} [Fintype X] [DecidableEq X] (x : X → ℂ)
    {H : Bank k 0} {A B : CMatrix X} (ha : H.charge R 0 n → A = 0)
    (ha' : ¬ H.charge R 0 n → A = 1) (hb : H.charge R 0 n → B = 0) :
    0 ≤ energy A x ∧ (energy A x = 0 → energy B x = 0) := by
  by_cases h : H.charge R 0 n
  · simp [ha h,hb h,energy]
  rw [ha' h,energy_one]
  refine ⟨weight_nonneg _,fun he => ?_⟩
  have hx : x = 0 := by
    have h' := (weight_l2 x).trans he
    exact (EuclideanSpace.equiv X ℂ).symm.map_eq_zero_iff.mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp h'))
  simp [hx,energy]

end QuantumSwitch.Accuracy.Optimal.Program
