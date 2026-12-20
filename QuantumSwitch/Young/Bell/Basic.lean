import QuantumSwitch.Channels.Words

/-!
# Insertion of a maximally entangled pair into one vacant port

The distinguished leg is first. The remaining n positions are in the
original order, and the occupied input omits position r.
-/

open QIT Matrix
open scoped ComplexOrder

noncomputable section
namespace QuantumSwitch.Young.Bell

variable (T : Type) [Fintype T] [DecidableEq T] {n : ℕ}

abbrev Rest (r : Fin n) := {j : Fin n // j ≠ r} → T

def restrict (r : Fin n) (w : Words n T) : Rest T r := fun j => w j

def J (r : Fin n) : Matrix (T × Words n T) (Rest T r) ℂ :=
  Matrix.of fun p w => if p.1 = p.2 r ∧ restrict T r p.2 = w
    then ((Real.sqrt (Fintype.card T))⁻¹ : ℂ) else 0

def Γ (n : ℕ) : CMatrix (T × Words n T) :=
  ∑ r : Fin n, J T r * (J T r)ᴴ

variable {T}

@[simp] theorem J_entry (r : Fin n) (p : T × Words n T) (w : Rest T r) :
    J T r p w = if p.1 = p.2 r ∧ restrict T r p.2 = w
      then ((Real.sqrt (Fintype.card T))⁻¹ : ℂ) else 0 := rfl

theorem Γ_nonneg (n : ℕ) : (Γ T n).PosSemidef := by
  exact Matrix.posSemidef_sum _ (fun _ _ => Matrix.posSemidef_self_mul_conjTranspose _)

end QuantumSwitch.Young.Bell
