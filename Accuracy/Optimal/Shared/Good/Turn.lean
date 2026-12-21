import Accuracy.Optimal.Shared.Good.Insert
import Accuracy.Optimal.Precision.GoodTail

/-! # Exchanging the two active private coordinates -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

def turn (b : Bit) (z : Release k) : Release k :=
  match z with
  | some (a,x,y) => if b = 0 then some (a,x,y) else some (a,y,x)
  | none => none

theorem turn_turn (b : Bit) : Involutive (turn b (k:=k)) := by
  rintro (_|⟨a,x,y⟩)
  · rfl
  by_cases h : b = 0 <;> simp [turn,h]

def cellSwap (k : ℕ) (b : Bit) := (turn_turn (k:=k) b).toPerm

def tapeSwap (k q : ℕ) (b : Bit) : Tape k q ≃ Tape k q :=
  Equiv.arrowCongr (Equiv.refl _) (cellSwap k b)

def mirror (b : Bit) (A : CMatrix (Tape k q)) :=
  A.submatrix (tapeSwap k q b) (tapeSwap k q b)

def coord (b : Bit) (A : CMatrix (Fin k)) : CMatrix (Release k) :=
  Precision.expose (Precision.groups (fun _ => if b = 0 then A ⊗ₖ (1 : CMatrix (Fin k))
    else (1 : CMatrix (Fin k)) ⊗ₖ A))

theorem factor_coord (b : Bit) (A : CMatrix (Fin k)) :
    (factor A 1).submatrix (cellSwap k b) (cellSwap k b) = coord b A := by
  ext u v
  change factor A 1 (turn b u) (turn b v) = _
  rcases u with _|⟨a,x,y⟩ <;> rcases v with _|⟨c,i,j⟩
  · rfl
  · by_cases hb : b = 0 <;> simp [coord,turn,hb,Precision.expose,factor]
  · by_cases hb : b = 0 <;> simp [coord,turn,hb,Precision.expose,factor]
  by_cases hb : b = 0 <;> by_cases ha : a = c <;>
    simp [coord,turn,hb,Precision.expose,factor,Precision.groups,Matrix.one_apply,ha,mul_comm]

theorem site_mirror (s : Fin q) (b : Bit) (A : CMatrix (Release k)) :
    mirror b (atSite s A) = atSite s (A.submatrix (cellSwap k b) (cellSwap k b)) := by
  ext x y
  have he : (∀ t, t ≠ s → tapeSwap k q b x t = tapeSwap k q b y t) ↔
      (∀ t, t ≠ s → x t = y t) := by
    simp [tapeSwap]
  rw [mirror,submatrix_apply,atSite_entry,atSite_entry]
  simp only [he]
  rfl

def cut (k q h : ℕ) (b : Bit) := mirror b (trim k q h)

theorem cut_proj (b : Bit) (h : ℕ) : IsStarProjection (cut k q h b) := by
  constructor
  · change cut k q h b * cut k q h b = _
    rw [cut,mirror,submatrix_mul_equiv,trim_square]
  change (cut k q h b)ᴴ = _
  rw [cut,mirror,conjTranspose_submatrix,trim_adjoint]

theorem cut_cover [NeZero k] (b : Bit) (h : ℕ) :
    cut k q (h+1) b * cut k q h b = cut k q h b := by
  rw [cut,cut,mirror,mirror,submatrix_mul_equiv,trim_cover]

theorem cut_insert [NeZero k] (b : Bit) (h : ℕ) (s : Fin q) (M : CMatrix (Release k)) :
    cut k q (h+1) b * atSite s M * cut k q h b = atSite s M * cut k q h b := by
  let A := M.submatrix (cellSwap k b) (cellSwap k b)
  have he : mirror b (atSite s A) = atSite s M := by
    rw [site_mirror]
    congr 1
    ext x y
    exact congrArg₂ M (turn_turn b x) (turn_turn b y)
  rw [← he,cut,cut,mirror,mirror,mirror,submatrix_mul_equiv,submatrix_mul_equiv,
    trim_insert,submatrix_mul_equiv]

end QuantumSwitch.Accuracy.Optimal.Shared.Good
