import Accuracy.Lower.Mass
import QuantumSwitch.Circuits.Comb

/-!
# Backward contraction of pure circuits

The identity suffix need only consist of pairs of fillings with
identity mixed Gram matrix. A zero mixed Gram matrix at the last
changed time annihilates the entire inner product. Arbitrary earlier
changes, including different initial inputs, are allowed.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open QIT Matrix
open scoped ComplexConjugate Kronecker

abbrev Family (T : Register) (E : Type) (n : ℕ) := Fin n → E → CMatrix T

variable {T X Y : Register} {E : Type} [Fintype E] {n : ℕ}

def innerStep (A B : E → CMatrix T) : CMatrix T := ∑ e, (A e)ᴴ * B e

def lines (c : Comb T X Y n) (A : Family T E n) (h : Fin n → E) :
    c.env → Matrix Y X ℂ := c.amp (fun j => A j (h j))

def gram (c : Comb T X Y n) (A B : Family T E n) : CMatrix X :=
  ∑ h, ∑ k, (lines c A h k)ᴴ * lines c B h k

theorem sum_cons {Z : Type} [AddCommMonoid Z] (g : (Fin (n+1) → E) → Z) :
    ∑ h, g h = ∑ e, ∑ h : Fin n → E, g (Fin.cons e h) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => E)).sum_comp g, Fintype.sum_prod_type]
  rfl

theorem gram_step (R : Register) (U : Matrix (T × R) X ℂ) (hu : Uᴴ * U = 1)
    (c : Comb T (T.tensor R) Y n) (A B : Family T E (n+1)) :
    gram (.step R U hu c) A B = Uᴴ * (∑ e, (A 0 e ⊗ₖ (1 : CMatrix R))ᴴ *
      gram c (fun j => A j.succ) (fun j => B j.succ) * (B 0 e ⊗ₖ (1 : CMatrix R))) * U := by
  unfold gram
  rw [sum_cons]
  simp only [lines, Comb.amp, Fin.cons_succ, Fin.cons_zero, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem gram_step_one (R : Register) (U : Matrix (T × R) X ℂ) (hu : Uᴴ * U = 1)
    (c : Comb T (T.tensor R) Y n) (A B : Family T E (n+1))
    (h : gram c (fun j => A j.succ) (fun j => B j.succ) = 1) :
    gram (.step R U hu c) A B =
      Uᴴ * (innerStep (A 0) (B 0) ⊗ₖ (1 : CMatrix R)) * U := by
  rw [gram_step, h]
  congr 2
  simp only [Matrix.mul_one, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one]
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [innerStep, Matrix.sum_apply, Finset.sum_mul]

theorem gram_one (c : Comb T X Y n) (A B : Family T E n)
    (h : ∀ j, innerStep (A j) (B j) = 1) : gram c A B = 1 := by
  induction c with
  | finish K D hD =>
    simpa [gram, lines, Comb.amp] using hD
  | step R U hu c ih =>
    have he := ih (fun j => A j.succ) (fun j => B j.succ) (fun j => h j.succ)
    rw [gram_step_one R U hu c A B he, h, Matrix.one_kronecker_one, Matrix.mul_one, hu]

theorem gram_zero (c : Comb T X Y n) (A B : Family T E n)
    (s : Fin n) (hs : innerStep (A s) (B s) = 0)
    (ht : ∀ j, s < j → innerStep (A j) (B j) = 1) : gram c A B = 0 := by
  induction c with
  | finish _ _ _ => exact Fin.elim0 s
  | step R U hu c ih =>
    cases s using Fin.cases with
    | zero =>
      have he := gram_one c (fun j => A j.succ) (fun j => B j.succ)
        (fun j => ht j.succ (Fin.succ_pos _))
      rw [gram_step_one R U hu c A B he, hs, Matrix.zero_kronecker, Matrix.mul_zero,
        Matrix.zero_mul]
    | succ s =>
      have he := ih (fun j => A j.succ) (fun j => B j.succ) s hs
        (fun j hj => ht j.succ (Fin.succ_lt_succ_iff.mpr hj))
      rw [gram_step, he]
      simp

end QuantumSwitch.Accuracy.Lower.Frame
