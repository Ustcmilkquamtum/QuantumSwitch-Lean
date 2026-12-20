import Accuracy.Lower.Past.Split

/-!
# Compatibility of the two Bell projections with the history layout
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower
open QuantumSwitch.Paper.Lower.Reverse (Wave Site half stored ref target link_apply)

variable {k n : ℕ} {G : Type} {s : Fin n} (t : Back k G s) (x : Head k s)

theorem at_x (i : I s) :
    (join s k G (t,x)).1 (stored i) = X x i := by
  simp [join,stored,splice,X,i.property]

theorem at_y : (join s k G (t,x)).1 (half s) = Y x := by
  simp [join,half,splice,Y,endAt]

theorem shift_x (i : I s) (a : Fin k) :
    update (join s k G (t,x)).1 (stored i) a =
      (join s k G (t,setX x i a)).1 := by
  funext r
  rcases r with (_ | j) | (_ | j)
  · simp [join,stored,setX]
  · by_cases h : j = i.val
    · subst j
      simp [stored,join,splice,i.property,setX]
    have hn (hj : j ≤ s) : (⟨j,hj⟩ : I s) ≠ i := fun he => h (congrArg Subtype.val he)
    by_cases hj : j ≤ s <;> simp [join,stored,h,splice,hj,setX,hn]
  · simp [join,stored,setX]
  · by_cases h : j = i.val
    · subst j
      simp [stored,join,splice,i.property,setX]
    have hn (hj : j ≤ s) : (⟨j,hj⟩ : I s) ≠ i := fun he => h (congrArg Subtype.val he)
    by_cases hj : j ≤ s <;> simp [join,stored,splice,hj,setX,hn]

theorem shift_ref (a : Fin k) :
    update (join s k G (t,x)).1 ref a = (join s k G (t,setRef x a)).1 := by
  funext r
  rcases r with (_ | j) | (_ | j) <;> simp [join,ref,setRef]

theorem shift_y (a : Fin k) :
    update (join s k G (t,x)).1 (half s) a = (join s k G (t,setY x a)).1 := by
  funext r
  rcases r with (_ | j) | (_ | j)
  · simp [join,half,setY]
  · by_cases h : j = s
    · subst j
      simp [half,join,splice,endAt,setY]
    by_cases hj : j ≤ s <;> simp [join,half,splice,hj,setY,endAt,h]
  · simp [join,half,setY]
  · by_cases h : j = s
    · subst j
      simp [half,join,splice,endAt,setY]
    by_cases hj : j ≤ s <;> simp [join,half,splice,hj,setY,endAt,h]

theorem front_early (i : I s) (v : Wave n (Fin k) G) :
    front t (Reverse.P i v) = early k i (front t v) := by
  funext y
  rw [front_apply,early_apply,link_apply (by simp [ref,stored]),at_x]
  simp only [front_apply,shift_ref,shift_x,Fintype.card_fin]
  rfl

theorem front_later (i : I s) (v : Wave n (Fin k) G) :
    front t (Reverse.Q s i v) = later k i (front t v) := by
  funext y
  rw [front_apply,later_apply,link_apply (by simp [half,stored]),at_x,at_y]
  simp only [front_apply,shift_y,shift_x,Fintype.card_fin]
  rfl

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
