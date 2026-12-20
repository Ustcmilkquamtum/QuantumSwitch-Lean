import Paper.Lower.Coherent.Occupied
import Paper.Lower.Pattern.Open

/-!
# Matching the transposition convention to chronological deletion of a slot
-/

namespace QuantumSwitch.Paper.Lower.Coherent

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open QuantumSwitch.Young
open QuantumSwitch.Young.Bell
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped ComplexConjugate

noncomputable section

open Equiv

variable {m : ℕ} {R : Type} (r : Fin (m+1))

def moveLast (j : Fin m) : {i // i ≠ r} :=
  ⟨shift r j.castSucc, by
    intro he
    apply Fin.castSucc_ne_last j
    exact (shift r).injective (he.trans (shift_first r).symm)⟩

def sorting : Perm (Fin m) :=
  .ofBijective (fun j => (finSuccAboveEquiv r).symm (moveLast r j))
    (Finite.injective_iff_bijective.mp (by
      intro i j h
      have he := (finSuccAboveEquiv r).symm.injective h
      exact Fin.castSucc_injective _ ((shift r).injective (congrArg Subtype.val he))))

theorem sorting_spec (j : Fin m) :
    r.succAbove (sorting r j) = shift r j.castSucc := by
  exact congrArg Subtype.val ((finSuccAboveEquiv r).apply_symm_apply (moveLast r j))

/-- Converts from the occupied coordinates of the assembly to chronological
order, deleting exactly the vacant slot. -/
def chrono (R : Type) (r : Fin (m+1)) : Words m R ≃ Words m R :=
  (sorting r).arrowCongr (Equiv.refl R)

theorem chrono_trim (y : Words (m+1) R) :
    chrono R r (trim (y ∘ shift r)) = y ∘ r.succAbove := by
  funext i
  obtain ⟨j,rfl⟩ := (sorting r).surjective i
  change y (shift r ((sorting r).symm (sorting r j)).castSucc) = y (r.succAbove (sorting r j))
  rw [Equiv.symm_apply_apply,sorting_spec]

variable [Fintype R] [DecidableEq R]

theorem chrono_window (k : ℕ) (x y : Words m R) :
    Environment.window R m k (chrono R r x) (chrono R r y) =
      Environment.window R m k x y :=
  window_entry k (sorting r).symm x y

theorem arm_entry (i : R) (y : Words (m+1) R) (x : Words m R) :
    arm R m r (i,y) x =
      if i = y r ∧ y ∘ r.succAbove = chrono R r x then Pattern.β R else 0 := by
  rw [arm,onPorts_mul,lastPort_apply]
  have he : trim (y ∘ shift r) = x ↔ y ∘ r.succAbove = chrono R r x := by
    rw [← chrono_trim,Equiv.apply_eq_iff_eq]
  simp [he, Pattern.β]

end

end QuantumSwitch.Paper.Lower.Coherent
