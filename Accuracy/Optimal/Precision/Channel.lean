import Accuracy.Optimal.Precision.Prepare
import Accuracy.Optimal.Precision.Core

/-!
# Physical channels with a common reset

The A input has the extra coherent inverse of T. Pullbacks are first
computed in the raw two-stage basis, then transported by the input
rotation and retraction. This also transports mixed zero identities.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}

variable [NeZero k] [NeZero K]

def install (A : Active k K) (R : CMatrix (Code k K)) : Box k K :=
  fun e => A e.2 * R * retract e.1

def pull (A B : Active k K) : CMatrix (Code k K) :=
  ∑ e, (A e)ᴴ * B e

theorem install_pull (A B : Active k K) (R S : CMatrix (Code k K)) :
    innerStep (T := Device k K) (install A R) (install B S) =
      ∑ f, (retract f)ᴴ * (Rᴴ * pull A B * S) * retract f := by
  simp only [innerStep, Fintype.sum_prod_type, install, pull, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

theorem install_zero (A B : Active k K) (R S : CMatrix (Code k K)) (h : pull A B = 0) :
    innerStep (T := Device k K) (install A R) (install B S) = 0 := by
  simp [install_pull, h]

theorem install_iso (A : Active k K) (R : CMatrix (Code k K))
    (hA : pull A A = 1) (hR : Rᴴ * R = 1) :
    innerStep (T := Device k K) (install A R) (install A R) = 1 := by
  simpa [install_pull, hA, hR] using retract_iso k K

def boxA (G : Geometry k) (O : Angles k K) (F : Frames k K) : Box k K :=
  install (coreA G O F.VA) (twist F.T)

def boxB (F : Frames k K) : Box k K :=
  install (coreB F) 1

theorem boxA_iso (G : Geometry k) (O : Angles k K) (F : Frames k K) :
    innerStep (T := Device k K) (boxA G O F) (boxA G O F) = 1 :=
  install_iso _ _ (coreA_isometry G O F.VA) (twist_iso F.T)

theorem boxB_iso (F : Frames k K) :
    innerStep (T := Device k K) (boxB F) (boxB F) = 1 :=
  install_iso _ _ (coreB_isometry F) (by simp)

def physicalChannel (A : Box k K) (h : innerStep (T := Device k K) A A = 1) :
    Channel (Port k K) (Port k K) where
  map := MatrixMap.ofKraus A
  completelyPositive := MatrixMap.ofKraus_completelyPositive _
  tracePreserving := by
    apply MatrixMap.ofKraus_isTracePreserving_of_krausAdjoint_one
    simpa [MatrixMap.krausAdjoint, innerStep] using h
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.ofKraus_completelyPositive _)

def chanA (G : Geometry k) (O : Angles k K) (F : Frames k K) :
    Channel (Port k K) (Port k K) := physicalChannel _ (boxA_iso G O F)

def chanB (F : Frames k K) : Channel (Port k K) (Port k K) :=
  physicalChannel _ (boxB_iso F)

/-- Code inputs retain the trivial reset label. -/
theorem install_code (A : Active k K) (R : CMatrix (Code k K)) (e : Env k K)
    (y : Port k K) (u : Code k K) :
    install A R e y (codePort u) = if e.1 = none then (A e.2 * R) y u else 0 := by
  simp [install, retract_mul]

theorem boxA_start (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (e : Env k K) (y : Port k K) (a : Tag K) (i : Data k) :
    boxA G O F e y (codePort (a,0,i)) =
      if e.1 = none then coreA G O F.VA e.2 y (a,0,i) else 0 := by
  rw [boxA, install_code, twist_row]
  simp

theorem boxA_middle (G : Geometry k) (O : Angles k K) (F : Frames k K)
    (e : Env k K) (y : Port k K) (a : Tag K) (i : Data k) :
    boxA G O F e y (codePort (a,1,i)) =
      if e.1 = none then ∑ j : Data k, coreA G O F.VA e.2 y (a,1,j) *
        conj ((F.T a).val i j) else 0 := by
  rw [boxA, install_code, twist_row]
  simp

theorem boxB_code (F : Frames k K) (e : Env k K) (y : Port k K) (u : Code k K) :
    boxB F e y (codePort u) = if e.1 = none then coreB F e.2 y u else 0 := by
  rw [boxB, install_code, Matrix.mul_one]

end QuantumSwitch.Accuracy.Optimal.Precision
