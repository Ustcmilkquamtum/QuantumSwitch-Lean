import Accuracy.TwoSidedCorrection.EarlyNatural
import Accuracy.TwoSidedCorrection.ReadoutPrefix

/-!
# Fixing a Kraus word of the early calls

The visible vector is unnormalized, so summing the outer products over
words gives the physical mixed program without any conditioning.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Program

open Matrix Auxiliary Tracial Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {T E γ : Type} {n : ℕ}

abbrev EarlyInput (n : ℕ) (T : Type) := Unit × Visible n T

def sample (V : Matrix (T × E) T ℂ) [Fintype T] (e : Words n E) (p : EarlyInput n T) :=
  earlyVector n V (joinWords _ T E (p.2,e))

def selectWord (T : Type) [DecidableEq T] [DecidableEq E] (e : Words n E) :=
  (1 : Matrix (Early n T E) (Early n T E) ℂ).submatrix (fun u => joinWords _ T E (u,e)) id

def eraseWord (γ : Type) [DecidableEq γ] [DecidableEq E] (e : Words n E) :=
  (1 : Matrix (γ × Words n E) (γ × Words n E) ℂ).submatrix
    (fun p : γ × Words n Unit => (p.1,e)) id

def writeLate (n : ℕ) (T : Type) [DecidableEq T] (v : γ → ℂ) :=
  ket v ⊗ₖ (1 : Matrix (Visible n T) (Visible n T) ℂ)

def newLate (n : ℕ) (v : γ → ℂ) : Matrix (γ × Words n Unit) (Unit × Words n Unit) ℂ :=
  Matrix.of fun p _ => v p.1

variable [DecidableEq T] [DecidableEq E] [DecidableEq γ]

theorem selectWord_frame (e : Words n E) :
    spectator γ (selectWord T e) =
      onRecord (joinInput n T E γ) (joinInput n T Unit γ) (eraseWord γ e) := by
  apply ext_frame (joinInput n T Unit γ) (joinInput n T E γ)
  ext ⟨⟨_,u⟩,g,z⟩ ⟨⟨_,v⟩,h,w⟩
  simp only [Matrix.submatrix_apply, onRecord, Equiv.symm_apply_apply]
  change (1 : Matrix γ γ ℂ) g h *
    (1 : Matrix (Early n T E) (Early n T E) ℂ) (joinWords _ T E (u,e))
      (joinWords _ T E (v,w)) = _
  simp [spectator, eraseWord, Matrix.one_apply, ite_and]
  split_ifs <;> grind

omit [DecidableEq γ] in
theorem writeLate_frame (v : γ → ℂ) :
    writeLate n T v =
      onRecord (joinInput n T Unit Unit) (joinInput n T Unit γ) (newLate n v) := by
  apply ext_frame (joinInput n T Unit γ) (joinInput n T Unit Unit)
  ext ⟨⟨_,u⟩,g,z⟩ ⟨⟨_,w⟩,_,a⟩
  simp only [Matrix.submatrix_apply, onRecord, Equiv.symm_apply_apply]
  change v g * (1 : Matrix (Visible n T) (Visible n T) ℂ) u w = _
  simp [spectator, newLate, Matrix.one_apply, mul_ite, ite_mul]

variable [Fintype T] [Fintype E]

omit [Fintype T] [Fintype E] in
theorem selectWord_apply (e : Words n E) (u : Visible n T) (v : Early n T E) :
    selectWord T e u v = if joinWords _ T E (u,e) = v then 1 else 0 := by
  simp [selectWord, Matrix.one_apply]

theorem input_sample (V : Matrix (T × E) T ℂ) (e : Words n E) :
    spectator T (spectator (Late n T E) (selectWord T e)) * combinedInput n V * addUnit T =
      spectator T (writeLate n T (lateVector n V)) * single T (sample V e) := by
  rw [combinedInput, spectator_mul]
  ext ⟨x,g,u⟩ y
  simp [spectator, writeLate, Matrix.mul_apply, Fintype.sum_prod_type, single, sample,
    addUnit, ket, Matrix.one_apply, selectWord_apply, ite_mul, mul_ite, sum_ite_irrel, mul_comm]

end

end QuantumSwitch.Accuracy.TwoSided.Program
