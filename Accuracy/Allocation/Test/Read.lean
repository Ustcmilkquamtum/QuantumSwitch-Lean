import Accuracy.Allocation.Test.Tag
import Accuracy.Allocation.Test.Data
import Accuracy.TwoSidedCorrection.Wires

/-! # Reading named output coordinates and suppressing forbidden sectors -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def ket (x : X) : Ket X := Matrix.single x () 1

def read (f : Y → X) : Matrix Y X ℂ := (1 : CMatrix X).submatrix f id

def mask (w : X → Prop) [DecidablePred w] : CMatrix X :=
  diagonal (fun x => if w x then 1 else 0)

theorem read_norm {f : Y → X} (hf : Function.Injective f) : ‖read f‖ ≤ 1 :=
  (TwoSided.Auxiliary.norm_submatrix_le _ hf Function.injective_id).trans
    (TwoSided.opNorm_one_le X)

omit [DecidableEq Y] [Fintype Y] in
theorem read_eval (f : Y → X) {Z : Type} (V : Matrix X Z ℂ) (y : Y) (i : Z) :
    (read f * V) y i = V (f y) i := by
  simp [read,Matrix.mul_apply,Matrix.one_apply,ite_mul]

omit [DecidableEq Y] [Fintype Y] in
theorem ket_eval (O : Matrix Y X ℂ) (x : X) (y : Y) :
    (O * ket x) y () = O y x := by
  simp [ket,Matrix.mul_apply,Matrix.single_apply,mul_ite]

theorem mask_norm (w : X → Prop) [DecidablePred w] : ‖mask w‖ ≤ 1 := by
  apply Cut.Good.contraction
  apply Cut.good_projection
  · ext i j
    by_cases h : i = j
    · subst j
      simp [mask,apply_ite (star : ℂ → ℂ)]
    · simp [mask,h,Ne.symm h]
  · rw [mask,Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    split <;> simp

theorem mask_eval (w : X → Prop) [DecidablePred w] (P : Ket X) (x : X) :
    (mask w * P) x () = if w x then P x () else 0 := by
  simp [mask,diagonal_mul,ite_mul]

variable {T : Register}

def flip (T : Register) : CMatrix T.controlled :=
  read (fun y : Fin 2 × T => (Equiv.swap (0:Fin 2) 1 y.1,y.2))

theorem flip_norm (T : Register) : ‖flip T‖ ≤ 1 := by
  apply read_norm
  rintro ⟨b,x⟩ ⟨d,y⟩
  simp

theorem flip_apply (V : Ket T.controlled) (b : Fin 2) (x : T) :
    (flip T * V) (b,x) () = V (Equiv.swap (0:Fin 2) 1 b,x) () := by
  rw [flip,read_eval]

end QuantumSwitch.Accuracy.Allocation.Test
