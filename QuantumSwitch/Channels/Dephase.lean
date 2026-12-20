import QuantumSwitch.Channels.Wires

/-!
# Forgetting a coherently recorded label

Only matrix entries between two different labels vanish. The result is a
channel for every label function, including noninjective label functions.
-/

namespace QuantumSwitch.Wires

open QIT Matrix

noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def copyLabel (f : A → B) : ReferenceIsometry A (A × B) :=
  ReferenceIsometry.ofInjective (fun a => (a,f a)) (fun _ _ h => congrArg Prod.fst h)

theorem copyLabel_entry (f : A → B) (i j : A) (b : B) :
    (copyLabel f).matrix (i,b) j = if i = j ∧ b = f j then 1 else 0 := by
  change (if (i,b) = (j,f j) then (1 : ℂ) else 0) = _
  simp only [Prod.mk.injEq]

def dephase (f : A → B) : Channel A A := (copyLabel f).outputChannel

theorem dephase_entry (f : A → B) (X : CMatrix A) (i j : A) :
    (dephase f).map X i j = if f i = f j then X i j else 0 := by
  rw [dephase, ReferenceIsometry.outputChannel_map]
  change (∑ b, ((copyLabel f).matrix * X * (copyLabel f).matrixᴴ) (i,b) (j,b)) = _
  have h (b : B) :
      ((copyLabel f).matrix * X * (copyLabel f).matrixᴴ) (i,b) (j,b) =
      if b = f i then if b = f j then X i j else 0 else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, copyLabel_entry]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · by_cases hi : b = f i <;> by_cases hj : b = f j <;> simp [hi, hj]
      · intro a _ ha
        simp [Ne.symm ha]
      · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  simp_rw [h]
  simp

end

end QuantumSwitch.Wires
