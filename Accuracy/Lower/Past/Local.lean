import Accuracy.Lower.Past.Pin
import Accuracy.Lower.Past.Step

/-!
# Diagonal and constant Gram kernel on the last replacement coordinate
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

variable {k r n : ℕ} [NeZero k] {s : Fin n} (F : Operations k n)
  (ω : I s → Flag)

theorem pin_change (x : Head k s) (i : Fin k) :
    update (pin F ω x) s (pin F ω (setY x i) s) = pin F ω (setY x i) := by
  funext j e
  by_cases h : j = s
  · subst j
    rw [update_self]
  rw [update_of_ne h]
  by_cases hj : j ≤ s
  · have hne : (⟨j,hj⟩ : I s) ≠ endAt s := fun he => h (congrArg Subtype.val he)
    simp [pin,hj,setY,hne]
  · simp [pin,hj]

theorem pin_future (x : Head k s) (j : Fin n) (hj : s < j) :
    pin F ω x j = F j := by
  funext e
  simp [pin,not_le_of_gt hj]

variable (ω' : I s → Flag)

theorem pin_step (x y : Head k s) :
    innerStep (pin F ω x s) (pin F ω' y s) =
      (F s (ω (endAt s),x.2 (endAt s)))ᴴ * F s (ω' (endAt s),y.2 (endAt s)) := by
  rw [innerStep,Finset.sum_eq_single (choices k)]
  · simp [pin,endAt]
  · intro e _ he
    simp [pin,he]
  · simp

variable (G : Experiment k r n)

theorem pin_pair (hω : ω (endAt s) = replace) (hω' : ω' (endAt s) = replace)
    (x y : Head k s) (i j : Fin k) :
    innerStep (pin G.run.family ω (setY x i) s) (pin G.run.family ω' (setY y j) s) =
      if i = j then innerStep (pin G.run.family ω (setY x 0) s)
        (pin G.run.family ω' (setY y 0) s) else 0 := by
  simp only [pin_step,hω,hω',setY,update_self]
  exact step_pair _ _ _ _ _ _

theorem pin_kernel (C : Protocol k n)
    (hω : ω (endAt s) = replace) (hω' : ω' (endAt s) = replace)
    (x y : Head k s) (i j : Fin k) :
    Frame.gram C (pin G.run.family ω (setY x i)) (pin G.run.family ω' (setY y j)) =
      if i = j then Frame.gram C (pin G.run.family ω (setY x 0))
        (pin G.run.family ω' (setY y 0)) else 0 := by
  obtain ⟨L,hL⟩ := gram_local C (pin G.run.family ω x) (pin G.run.family ω' y) s
    (by intro t ht; rw [pin_future _ _ _ t ht,pin_future _ _ _ t ht,G.run.iso])
  have h (a b : Fin k) :
      Frame.gram C (pin G.run.family ω (setY x a)) (pin G.run.family ω' (setY y b)) =
      L (innerStep (pin G.run.family ω (setY x a) s) (pin G.run.family ω' (setY y b) s)) := by
    rw [← hL,pin_change,pin_change]
  rw [h,h,pin_pair ω ω' G hω hω']
  split <;> simp

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
