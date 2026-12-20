import Accuracy.Allocation.Bank
import Accuracy.Score.Sums

/-!
# Polynomial response of the retained histories

The cross term leaves the private overlap Γ. Only this overlap is
differentiated. No derivative of the square root is needed.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} {Z : CMatrix (Pair I)}

theorem Γ_jet (x : Raw (Pair I)) :
    Jet x (fun y => Γ (scaled y)) (unit 0 1) := by
  have he (i j : Pair I) :
      color I 0 * Matrix.single i j (1:ℂ) * (color I 1)ᴴ = unit 0 1 i j := by
    ext ⟨a,p⟩ ⟨b,q⟩
    rw [color_entry]
    simp only [unit,Matrix.single_apply,Prod.mk.injEq]
    by_cases h : a = 0 <;> by_cases k : b = 1 <;> simp [h,k,eq_comm]
  rw [show (fun y : Raw (Pair I) => Γ (scaled y)) = (fun y => 1 +
    color I 0 * scaled y * (color I 1)ᴴ + color I 1 * (scaled y)ᴴ * (color I 0)ᴴ) from
    funext fun _ => Γ_expand _]
  simpa only [zero_add,add_zero,Matrix.zero_mul,Matrix.mul_zero,he] using
    (((Jet.const x (1 : CMatrix (Letter I))).add
      (((Jet.raw x).left (color I 0)).right (color I 1)ᴴ)).add
      (((Jet.rawAdjoint x).left (color I 1)).right (color I 0)ᴴ))

def rawCross (X Y : Retained I m) (P : CMatrix (Words m (Letter I))) : CMatrix (Pair I) :=
  partialTraceB ((Y * Xᴴ) * ((1 : CMatrix (Pair I)) ⊗ₖ P))

def rawResponse (X Y : Retained I m) (x : Raw (Pair I)) :=
  rawCross X Y (power m (Γ (scaled x)))

theorem raw_jet (X Y : Retained I m) (x : Raw (Pair I)) :
    Jet x (rawResponse X Y)
      (fun i j => rawCross X Y (∑ t : Fin m, site (Γ (scaled x)) (unit 0 1 i j) t)) :=
  ((((Γ_jet x).power m).spectator (1 : CMatrix (Pair I))).left (Y * Xᴴ)).marginal

theorem raw_smooth (X Y : Retained I m) : Smooth (rawResponse X Y) :=
  (raw_jet X Y 0).smooth

theorem raw_dual (X Y : Retained I m) (P : CMatrix (Words m (Letter I))) (T : CMatrix (Pair I)) :
    (T * rawCross X Y P).trace = ((T ⊗ₖ P) * (Y * Xᴴ)).trace := by
  rw [Matrix.trace_mul_comm,rawCross,← trace_mul_kronecker_one_right_eq_partialTraceB,
    Matrix.mul_assoc _ (_ ⊗ₖ _), Matrix.kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_mul_comm]

def weighted (Z : CMatrix (Pair I)) (X : Retained I m) :=
  ((1 : CMatrix (Pair I)) ⊗ₖ power m (L Z)) * X

theorem weight_dual (X Y : Retained I m) (P : CMatrix (Words m (Letter I))) (T : CMatrix (Pair I)) :
    ((T ⊗ₖ P) * weighted Z Y * (weighted Z X)ᴴ).trace =
      (T * rawCross X Y (power m (L Z) * P * power m (L Z))).trace := by
  let V := (1 : CMatrix (Pair I)) ⊗ₖ power m (L Z)
  have hv : Vᴴ = V := by
    rw [show V = _ from rfl,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,power_adjoint,L_adjoint]
  change ((T ⊗ₖ P) * (V * Y) * (V * X)ᴴ).trace = _
  rw [Matrix.conjTranspose_mul,hv,← Matrix.mul_assoc,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,raw_dual]
  unfold V
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one, Matrix.mul_assoc]

theorem weight_eq (hz : ‖Z‖ ≤ 1/2) (X Y : Retained I m) :
    partialTraceB (weighted Z Y * (weighted Z X)ᴴ) =
      rawCross X Y (power m (Γ Z)) := by
  ext i j
  have he := weight_dual (Z := Z) X Y 1 (Matrix.single j i 1)
  rw [Matrix.mul_one,power_mul,L_square hz, Matrix.trace_single_mul,
    Matrix.mul_assoc,Matrix.trace_mul_comm,
    ← Matrix.kronecker,trace_mul_kronecker_one_right_eq_partialTraceB,Matrix.trace_mul_single] at he
  simpa using he

end QuantumSwitch.Accuracy.Allocation
