import QuantumSwitch.Channels.Mixture
import QuantumSwitch.Channels.Dephase
import QuantumSwitch.Circuits.Single

/-! # Computational-basis measurement and re-preparation of the switch control -/

open QIT Matrix
noncomputable section
namespace QuantumSwitch.Paper.Threshold

variable {T : Type} [Fintype T] [DecidableEq T] (c : Fin 2)

def includeBit (T : Type) [Fintype T] [DecidableEq T] (c : Fin 2) : ReferenceIsometry T (Fin 2 × T) :=
  ReferenceIsometry.ofInjective (Prod.mk c) (fun _ _ h => congrArg Prod.snd h)

theorem include_entry (x y : T) (i : Fin 2) :
    (includeBit T c).matrix (i,x) y = if i = c ∧ x = y then 1 else 0 := by
  change (if (i,x) = (c,y) then (1:ℂ) else 0) = _
  simp

def read : MatrixMap (Fin 2 × T) T :=
  MatrixMap.ofKraus (fun _ : Unit => (includeBit T c).matrixᴴ)

theorem read_apply (X : CMatrix (Fin 2 × T)) : read c X = controlBlock X c c := by
  ext x y
  fin_cases c <;> simp [read,MatrixMap.ofKraus,Matrix.mul_apply,Fintype.sum_prod_type,include_entry,
    Matrix.conjTranspose_apply,ite_mul,apply_ite]

def write (T : Type) [Fintype T] [DecidableEq T] (c : Fin 2) :=
  Channel.ofReferenceIsometry (includeBit T c)

theorem write_entry (X : CMatrix T) (a b : Fin 2) (x y : T) :
    (write T c).map X (a,x) (b,y) =
      if a = c ∧ b = c then X x y else 0 := by
  rw [write,Channel.ofReferenceIsometry_map,MatrixMap.ofReferenceIsometry_apply]
  by_cases h : a = c <;> by_cases h' : b = c <;>
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,
      include_entry,h,h',apply_ite,ite_mul]

def measure (T : Register) : Instrument T.controlled (fun _ : Fin 2 => T) where
  op := read
  cp c := MatrixMap.ofKraus_completelyPositive _
  total X := by
    simp only [read_apply,trace,diag_apply,controlBlock_apply]
    exact (Fintype.sum_prod_type (fun i : Fin 2 × T => X i i)).symm

end QuantumSwitch.Paper.Threshold
