import Accuracy.Lower.Past.Slice
import Paper.Lower.Reverse.Block

/-!
# Matrix units on the final replacement half and the captured inputs
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower.Reverse (Block)

variable {k n : ℕ} {s : Fin n}

def X (x : Head k s) (i : I s) : Fin k := (x.2 i).1

def setX (x : Head k s) (i : I s) (a : Fin k) : Head k s :=
  (x.1,update x.2 i (a,(x.2 i).2))

def setRef (x : Head k s) (a : Fin k) : Head k s := (a,x.2)

@[simp] theorem X_setX (x : Head k s) (i : I s) (a : Fin k) :
    X (setX x i a) i = a := by simp [X,setX]

@[simp] theorem setX_X (x : Head k s) (i : I s) :
    setX x i (X x i) = x := by simp [X,setX]

@[simp] theorem setX_setX (x : Head k s) (i : I s) (a b : Fin k) :
    setX (setX x i a) i b = setX x i b := by simp [setX]

@[simp] theorem Y_setX (x : Head k s) (i : I s) (a : Fin k) :
    Y (setX x i a) = Y x := by
  by_cases h : endAt s = i <;> simp [setX,Y,h]

@[simp] theorem X_setY (x : Head k s) (i : I s) (a : Fin k) :
    X (setY x a) i = X x i := by
  by_cases h : i = endAt s <;> simp [setY,X,h]

theorem setY_setX (x : Head k s) (i : I s) (a b : Fin k) :
    setY (setX x i a) b = setX (setY x b) i a := by
  by_cases h : i = endAt s
  · subst i
    simp [setY,setX]
  · simp [setY,setX,h,Ne.symm h,update_comm h]

def splitXY (k : ℕ) (i : I s) : Block (Head k s) (Frame.Pair k) where
  get x := (X x i,Y x)
  put x p := setX (setY x p.2) i p.1
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := by simp [setY_setX]

def unitY (s : Fin n) (a b : Fin k) : Module.End ℂ (Head k s → ℂ) where
  toFun v x := if Y x = a then v (setY x b) else 0
  map_add' u v := by funext x; by_cases h : Y x = a <;> simp [h]
  map_smul' z u := by funext x; by_cases h : Y x = a <;> simp [h]

theorem unitY_apply (a b : Fin k) (v : Head k s → ℂ) (x : Head k s) :
    unitY s a b v x = if Y x = a then v (setY x b) else 0 := rfl

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
