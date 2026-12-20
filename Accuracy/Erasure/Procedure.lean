import Accuracy.Erasure.Channel

/-! # Finite combs with input and output of different dimensions -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure
open Cut Score

/-- The input register of every call is `I`. Its output register `T`
can contain an extra erasure symbol. Isometries carry all memory,
including any purification of classical outcomes, to the final discard. -/
inductive Procedure (I : Type) [Fintype I] (T : Register) :
    Register → Register → ℕ → Type 1 where
  | finish {X Y : Register} (D : Register) (A : D → Matrix Y X ℂ)
      (h : ∑ d, (A d)ᴴ * A d = 1) : Procedure I T X Y 0
  | step {X Y : Register} {n : ℕ} (R : Register) (U : Matrix (I × R) X ℂ)
      (h : Uᴴ * U = 1) (next : Procedure I T (T.tensor R) Y n) : Procedure I T X Y (n+1)

namespace Procedure

variable {T X Y R : Register} {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  (V : ReferenceIsometry I T) (e : T) (K L : CMatrix I)

theorem prepare_iso (U : Matrix (I × R) X ℂ) (h : Uᴴ * U = 1) :
    ((V.matrix ⊗ₖ (1 : CMatrix R)) * U)ᴴ * ((V.matrix ⊗ₖ (1 : CMatrix R)) * U) = 1 := by
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ _ U,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    V.isometry,Matrix.one_mul,Matrix.one_kronecker_one,Matrix.one_mul,h]

/-- Translate to square-input combs by an isometry on the input of each
query. The extra outcome of the square extension has zero amplitude. -/
def square {X Y : Register} {n : ℕ} (c : Procedure I T X Y n) : Comb T X Y n :=
  match c with
  | .finish D A h => .finish D A h
  | .step R U h d => .step R _ (prepare_iso V U h) (square d)

/-- Amplitudes built from rectangular Kraus matrices only. The middle
summand of the recursive index is a zero block for comparison to the
square comb. It is absent from the physical Kraus family `ops`. -/
def history {X Y : Register} {n : ℕ} (c : Procedure I T X Y n) :
    (j : times (c.square V)) → Words (path (c.square V) j).m I →
      Matrix (Y × (c.square V).env) X ℂ :=
  match c with
  | .finish _ A _ => fun _ _ => stack A
  | .step R U _ d => fun j =>
      match j with
      | .inl j => fun z =>
        history d j z * (ops V e K L (.inl ()) ⊗ₖ (1 : CMatrix R)) * U
      | .inr (.inl _) => fun _ => 0
      | .inr (.inr j) => fun z =>
        history d j (fun i => z i.succ) *
          (ops V e K L (.inr (z (0 : Fin ((path (d.square V) j).m+1)))) ⊗ₖ (1 : CMatrix R)) * U

theorem history_eq (c : Procedure I T X Y n) (j : times (c.square V))
    (z : Words (path (c.square V) j).m I) :
    (path (c.square V) j).eval (trial V e K L) z = history V e K L c j z := by
  induction c with
  | finish D A h =>
    exact Matrix.one_mul (stack A)
  | step R U h d ih =>
    rcases j with j|j|j
    · change (path (d.square V) j).eval (trial V e K L) z *
        ((trial V e K L).data ⊗ₖ (1 : CMatrix R)) * ((V.matrix ⊗ₖ (1 : CMatrix R)) * U) =
          history V e K L d j z * (ops V e K L (.inl ()) ⊗ₖ (1 : CMatrix R)) * U
      erw [ih j _,← Matrix.mul_assoc,Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _),← Matrix.mul_kronecker_mul,
        data_input,Matrix.one_mul]
    · change (path (d.square V) j).eval (trial V e K L) z *
        ((trial V e K L).extra ⊗ₖ (1 : CMatrix R)) * ((V.matrix ⊗ₖ (1 : CMatrix R)) * U) = 0
      rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _),← Matrix.mul_kronecker_mul,
        extra_input,Matrix.zero_kronecker,Matrix.mul_zero,Matrix.zero_mul]
    · let i := z (0 : Fin ((path (d.square V) j).m+1))
      change (path (d.square V) j).eval (trial V e K L) (fun r => z r.succ) *
        ((trial V e K L).loss i ⊗ₖ (1 : CMatrix R)) * ((V.matrix ⊗ₖ (1 : CMatrix R)) * U) =
          history V e K L d j (fun r => z r.succ) * (ops V e K L (.inr i) ⊗ₖ (1 : CMatrix R)) * U
      erw [ih j _,← Matrix.mul_assoc,Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _),← Matrix.mul_kronecker_mul,
        loss_input,Matrix.one_mul]

end Procedure

end QuantumSwitch.Accuracy.Erasure
