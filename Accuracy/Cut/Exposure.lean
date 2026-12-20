import Accuracy.Cut.Measurements
import Accuracy.Cut.Simulation

/-!
# Reading a target at the cut or through a fixed continuation

An exposure is a fixed isometry on the public memory, identical for all
members of the score family. Its unused output is kept as columns. Such
processing leaves the private density exactly unchanged.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T : Register} {J I : Type} [Fintype I] [DecidableEq I]
  (V : ReferenceIsometry I T) (e : T)
  (D : J → Route T T.controlled T.controlled) {W : J → Register}

abbrev Exposure (W : J → Register) :=
  ∀ j, Matrix (T × W j) (T × (D j).stop.R) ℂ

def expose (s : Fin 2) (U : Exposure D W) (K L : CMatrix I) :
    View I T W (fun j => (D j).path.m) :=
  fun j => sheet fun z => U j * (D j).path.eval (trial V e K L) z * prepare V s

theorem exposed_polynomial (s : Fin 2) (U : Exposure D W) :
    Polynomial (expose V e D s U) (fun j => (D j).path.q) :=
  fun j i b => (D j).path.contract V e (U j) (prepare V s) b i

theorem exposed_hidden (s : Fin 2) (U : Exposure D W) (hu : ∀ j, (U j)ᴴ * U j = 1)
    (K L : CMatrix I) (j : J) :
    hidden (expose V e D s U K L j) = localState V (trial V e K L) (D j) s := by
  rw [expose, localState, Route.before, ← hidden_general_sheet, ← hidden_general_sheet]
  ext ⟨i,z⟩ ⟨i',z'⟩
  have he (P Q : Matrix (T × (D j).stop.R) T.controlled ℂ) :
      (U j * P * prepare V s)ᴴ * (U j * Q * prepare V s) =
      (P * prepare V s)ᴴ * (Q * prepare V s) := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U j)ᴴ,hu,Matrix.one_mul]
  exact congrArg (fun M => M i' i) (he _ _)

def direct : Exposure D (fun j => (D j).stop.R) := fun _ => 1

theorem direct_iso (j : J) : (direct D j)ᴴ * direct D j = 1 := by simp [direct]

def front (s : Fin 2) (K L : CMatrix I) :
    View I T (fun j => (D j).stop.R) (fun j => (D j).path.m) :=
  fun j => (D j).before (trial V e K L) (prepare V s)

theorem front_eq (s : Fin 2) : front V e D s = expose V e D s (direct D) := by
  funext K L j
  simp [front, expose, Route.before,direct]

theorem front_poly (s : Fin 2) : Polynomial (front V e D s) (fun j => (D j).path.q) := by
  rw [front_eq]
  exact exposed_polynomial _ _ _ _ _

omit [Fintype I] [DecidableEq I] in
theorem visible_sheet {Z A : Type} [Fintype Z] [Fintype A]
    (M : Z → Matrix (T × A) I ℂ) :
    visible (sheet M) =
      ∑ z, ∑ w, pure ((M z).submatrix (fun t => (t,w)) id) := by
  ext ⟨i,t⟩ ⟨i',t'⟩
  simp [visible,publicRows,sheet,Matrix.mul_apply,pure,Fintype.sum_prod_type,Matrix.sum_apply]

end QuantumSwitch.Accuracy.Cut
