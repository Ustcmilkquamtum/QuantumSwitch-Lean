import Accuracy.Lower.Rare.Experiment
import Accuracy.Lower.Frame.LocalGram
import Paper.Lower.Environment.Support

/-!
# Prefix and suffix coordinates at a fixed physical time
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k n : ℕ}

abbrev I (s : Fin n) := {i : Fin n // i ≤ s}
abbrev J (s : Fin n) := {i : Fin n // s < i}
abbrev Head (k : ℕ) (s : Fin n) := Fin k × (I s → Frame.Pair k)
abbrev Tail (C : Protocol k n) (s : Fin n) := (J s → Emission k) × C.env × Fin k

def endAt (s : Fin n) : I s := ⟨s,le_rfl⟩

def Y {s : Fin n} (x : Head k s) : Fin k := (x.2 (endAt s)).2

def setY {s : Fin n} (x : Head k s) (y : Fin k) : Head k s :=
  (x.1,update x.2 (endAt s) ((x.2 (endAt s)).1,y))

@[simp] theorem Y_setY {s : Fin n} (x : Head k s) (y : Fin k) : Y (setY x y) = y := by
  simp [Y,setY]

@[simp] theorem setY_Y {s : Fin n} (x : Head k s) : setY x (Y x) = x := by
  simp [setY,Y]

@[simp] theorem setY_setY {s : Fin n} (x : Head k s) (i j : Fin k) :
    setY (setY x i) j = setY x j := by
  simp [setY]

def history {s : Fin n} (ω : I s → Flag) (x : Head k s) (z : J s → Emission k)
    (i : Fin n) : Emission k :=
  if h : i ≤ s then (ω ⟨i,h⟩,x.2 ⟨i,h⟩) else z ⟨i,lt_of_not_ge h⟩

def slice (C : Protocol k n) (s : Fin n) (ω : I s → Flag) (t : Tail C s)
    (v : Rare.Vector C) (x : Head k s) : ℂ :=
  v ((history ω x t.1,t.2.1),x.1,t.2.2)

@[simp] theorem history_at {s : Fin n} (ω : I s → Flag) (x : Head k s)
    (z : J s → Emission k) :
    history ω x z s = (ω (endAt s), x.2 (endAt s)) := by
  simp [history,endAt]

theorem history_setY {s : Fin n} (ω : I s → Flag) (x : Head k s)
    (z : J s → Emission k) (i : Fin n) (hi : i ≠ s) (y : Fin k) :
    history ω (setY x y) z i = history ω x z i := by
  by_cases h : i ≤ s
  · have hn : (⟨i,h⟩ : I s) ≠ endAt s := fun he => hi (congrArg Subtype.val he)
    simp [history,h,setY,hn]
  · simp [history,h]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
