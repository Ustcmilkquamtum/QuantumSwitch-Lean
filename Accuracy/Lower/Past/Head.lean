import Accuracy.Lower.Past.Letters

/-!
# The two Bell tests restricted to the physical prefix
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k n : ℕ} {s : Fin n}

def early (k : ℕ) (i : I s) : Module.End ℂ (Head k s → ℂ) where
  toFun u x := if x.1 = X x i then (k : ℂ)⁻¹ * ∑ a, u (setX (setRef x a) i a) else 0
  map_add' u v := by
    funext x
    by_cases h : x.1 = X x i <;> simp [h,Finset.sum_add_distrib,mul_add]
  map_smul' z u := by
    funext x
    by_cases h : x.1 = X x i <;> simp [h,← Finset.mul_sum,mul_left_comm]

def later (k : ℕ) (i : I s) : Module.End ℂ (Head k s → ℂ) where
  toFun u x := if Y x = X x i then (k : ℂ)⁻¹ * ∑ a, u (setX (setY x a) i a) else 0
  map_add' u v := by
    funext x
    by_cases h : Y x = X x i <;> simp [h,Finset.sum_add_distrib,mul_add]
  map_smul' z u := by
    funext x
    by_cases h : Y x = X x i <;> simp [h,← Finset.mul_sum,mul_left_comm]

theorem early_apply (i : I s) (u : Head k s → ℂ) (x : Head k s) :
    early k i u x =
      if x.1 = X x i then (k : ℂ)⁻¹ * ∑ a, u (setX (setRef x a) i a) else 0 := rfl

theorem later_apply (i : I s) (u : Head k s → ℂ) (x : Head k s) :
    later k i u x =
      if Y x = X x i then (k : ℂ)⁻¹ * ∑ a, u (setX (setY x a) i a) else 0 := rfl

theorem unitY_early (i : I s) (a b : Fin k) (u : Head k s → ℂ) :
    unitY s a b (early k i u) = early k i (unitY s a b u) := by
  funext x
  have hr (v : Fin k) : Y (setRef x v) = Y x := rfl
  have hs (v : Fin k) : setY (setRef x v) b = setRef (setY x b) v := rfl
  have hf : (setY x b).1 = x.1 := rfl
  by_cases h : Y x = a <;>
    simp [unitY_apply,early_apply,hr,h,setY_setX,hs,hf]

theorem unitY_later (i : I s) (a b : Fin k) (u : Head k s → ℂ) (x : Head k s) :
    later k i (unitY s a b u) x =
      if Y x = X x i then (k : ℂ)⁻¹ * u (setX (setY x b) i a) else 0 := by
  simp [later_apply,unitY_apply,setY_setX]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
