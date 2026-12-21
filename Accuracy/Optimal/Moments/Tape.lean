import Accuracy.Optimal.Moments.Circuit
import QuantumSwitch.Channels.Words
import Mathlib.Analysis.Matrix.Order

/-!
# Tensor products on a variable-length tape

Splitting off the last index identifies a lifted operation with
identity on the complete old tape tensored with the new step. The
identity of matrices will also be used for nonunitary weights.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Lower Lower.Frame
open scoped Kronecker MatrixOrder ComplexOrder

variable {k n q : ℕ}

def peel (T X : Type) (n : ℕ) :
    Words n T × T × X ≃ Words (n+1) T × X where
  toFun z := (Fin.snoc z.1 z.2.1, z.2.2)
  invFun z := (Fin.init z.1,z.1 (Fin.last n),z.2)
  left_inv z := by simp
  right_inv z := by simp

def power (n : ℕ) {T : Type} (A : CMatrix T) : CMatrix (Words n T) :=
  Words.tensor (fun _ => A)

variable {T X : Type}

theorem power_one [DecidableEq T] : power n (1 : CMatrix T) = 1 :=
  Words.tensor_one n T

theorem power_mul [Fintype T] (A B : CMatrix T) :
    power n A * power n B = power n (A*B) :=
  Words.tensor_mul (fun _ => A) (fun _ => B)

theorem power_adjoint (A : CMatrix T) : (power n A)ᴴ = power n Aᴴ :=
  Words.tensor_adjoint (fun _ => A)

theorem power_last (A : CMatrix T) (x y : Words n T) (a b : T) :
    power (n+1) A (Fin.snoc x a) (Fin.snoc y b) =
       power n A x y * A a b := by
  simp only [power,Words.tensor_entry]
  rw [Fin.prod_univ_castSucc]
  simp

theorem peel_power (A : CMatrix T) (B : CMatrix X) :
    (power (n+1) A ⊗ₖ B).submatrix (peel T X n) (peel T X n) =
      power n A ⊗ₖ (A ⊗ₖ B) := by
  ext ⟨x,a,u⟩ ⟨y,b,v⟩
  simp [peel, Matrix.kroneckerMap_apply,power_last,mul_assoc]

theorem power_positive [Fintype T] [DecidableEq T] {A : CMatrix T}
    (ha : A.PosSemidef) : (power n A).PosSemidef := by
  let B := CFC.sqrt A
  have h : Bᴴ * B = A := by
    have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    rw [show Bᴴ = B from hB.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self A ha.nonneg
  rw [← h, ← power_mul, ← power_adjoint]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem kron_mono [Fintype T] [Fintype X] {A : CMatrix T} {B D : CMatrix X}
    (h : A.PosSemidef) (hg : B ≤ D) :
    A ⊗ₖ B ≤ A ⊗ₖ D := by
  have ht : A ⊗ₖ D - A ⊗ₖ B = A ⊗ₖ (D-B) := by
    ext
    simp [Matrix.kroneckerMap_apply, mul_sub]
  rw [← sub_nonneg,ht]
  exact (h.kronecker (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hg))).nonneg

theorem kron_mono_left [Fintype T] [Fintype X] {B : CMatrix X} {A D : CMatrix T}
    (h : B.PosSemidef) (hg : A ≤ D) :
    A ⊗ₖ B ≤ D ⊗ₖ B := by
  have ht : D ⊗ₖ B - A ⊗ₖ B = (D-A) ⊗ₖ B := by
    ext
    simp [Matrix.kroneckerMap_apply, sub_mul]
  rw [← sub_nonneg,ht]
  exact ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hg)).kronecker h).nonneg

namespace Chain

variable (P : Chain k q)

def peelAt (s : Fin q) :
    Tape k s.val × Release k × P.X s.succ ≃ P.Out s.succ :=
  peel (Release k) (P.X s.succ) s.val

theorem lifted_step (s : Fin q) (V : Basis k) :
    (P.lift s V).submatrix (P.peelAt s) id =
      (1 : CMatrix (Tape k s.val)) ⊗ₖ P.step s V := by
  classical
  ext ⟨x,r,b⟩ ⟨y,a⟩
  simp [lift,peelAt,peel,eq_comm (a := y), Matrix.kroneckerMap_apply,Matrix.one_apply,ite_mul]

theorem state_last (V : Basis k) (s : Fin q) (x : Tape k s.val)
    (r : Release k) (b : P.X s.succ) :
    P.state V s.succ (P.peelAt s (x,r,b)) =
      (P.step s V).mulVec (fun a => P.state V s.castSucc (x,a)) (r,b) := by
  rw [state_succ]
  simp [peelAt,peel,Matrix.mulVec,dotProduct]

end Chain
end QuantumSwitch.Accuracy.Optimal.Moments
