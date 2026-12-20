import Accuracy.Allocation.Types

/-!
# The two-color erasure experiment and its exponential tilt

A private letter contains the color, the input data and the emitted
flag. The no-erasure operator has a common private label on all inputs.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Physical

open Matrix QIT
open scoped ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register}
    (C : Layout I T) (p : ℝ)

def onData (x : T) : Prop := ∃ (c : Color) (i : I), x = C.D c i

open Classical in
def idle : CMatrix T :=
  diagonal fun x => if onData C x then (Real.sqrt (1-p) : ℂ) else 1

def base (a : Letter I) : CMatrix T :=
  Matrix.single (C.E a.1 a.2.2) (C.D a.1 a.2.1)
    (Real.sqrt (p / Fintype.card I) : ℂ)

def emit (U : CMatrix (Letter I)) (x : Letter I) : CMatrix T :=
  ∑ a, U x a • base C p a

def erased (Z : CMatrix (Pair I)) := emit C p (L Z)

def kraus (Z : CMatrix (Pair I)) : Option (Letter I) → CMatrix T
  | none => idle C p
  | some x => erased C p Z x

def tiltScale (p : ℝ) := Real.sqrt ((1-2*p)/(1-p))

open Classical in
def extra : CMatrix T :=
  diagonal fun x => if onData C x then 0 else (Real.sqrt (1-(tiltScale p)^2) : ℂ)

def tilted (Z : CMatrix (Pair I)) : Option (Option (Letter I)) → CMatrix T
  | none => extra C p
  | some none => (tiltScale p : ℂ) • idle C p
  | some (some x) => (Real.sqrt 2 : ℂ) • erased C p Z x

omit [Fintype I] [DecidableEq I] in
theorem onData_D (c : Color) (i : I) : onData C (C.D c i) := ⟨c,i,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem not_onData_s : ¬ onData C C.s := by
  rintro ⟨c,i,h⟩
  simp [Layout.s,Layout.D] at h

omit [Fintype I] [DecidableEq I] in
theorem data_inj (c d : Color) (i k : I) :
    C.D c i = C.D d k ↔ c = d ∧ i = k := by simp [Layout.D]

omit [Fintype I] [DecidableEq I] in
theorem flag_inj (c d : Color) (i k : I) :
    C.E c i = C.E d k ↔ c = d ∧ i = k := by simp [Layout.E]

omit [Fintype I] [DecidableEq I] in
theorem idle_D (c : Color) (i : I) (y : T) :
    idle C p y (C.D c i) = if y = C.D c i then (Real.sqrt (1-p) : ℂ) else 0 := by
  by_cases h : y = C.D c i <;> simp [idle,h,onData_D]

omit [Fintype I] [DecidableEq I] in
theorem idle_off {x : T} (hx : ¬ onData C x) (y : T) :
    idle C p y x = if y = x then 1 else 0 := by
  by_cases h : y = x <;> simp [idle,h,hx]

omit [DecidableEq I] in
theorem emit_D (U : CMatrix (Letter I)) (a : Letter I) (c : Color) (i : I) (y : T) :
    emit C p U a y (C.D c i) =
      ∑ u : I, if y = C.E c u then U a (c,i,u) * (Real.sqrt (p/Fintype.card I) : ℂ)
        else 0 := by
  classical
  rw [emit, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single c]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun u _ => ?_
      simp [base, Matrix.single_apply, eq_comm]
    · intro j _ h
      simp [base,data_inj,h]
    · simp
  · intro d _ h
    simp [base,data_inj,h]
  · simp

omit [DecidableEq I] in
theorem emit_off (U : CMatrix (Letter I)) (a : Letter I) {x : T} (hx : ¬ onData C x)
    (y : T) : emit C p U a y x = 0 := by
  have h : ∀ c i, C.D c i ≠ x := fun c i h => hx ⟨c,i,h.symm⟩
  simp [emit,base,Matrix.sum_apply,h]

def scaleMap {H : History} (M : ℕ) (s₀ s₁ : ℝ) (Q : SlotsMap I T H) : SlotsMap I T H :=
  fun j w => ((s₀:ℂ)^(M-H.m j) * (s₁:ℂ)^H.m j) • Q j w

def rescaled {H : History} (M : ℕ) (p : ℝ) (Q : SlotsMap I T H) : SlotsMap I T H :=
  scaleMap M (tiltScale p) (Real.sqrt 2) Q

end QuantumSwitch.Accuracy.Allocation.Physical
