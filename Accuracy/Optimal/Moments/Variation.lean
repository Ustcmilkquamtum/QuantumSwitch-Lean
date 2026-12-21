import Accuracy.Optimal.Moments.MixForm

/-! # The linear term and the exact remainder of a matrix power -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

section
variable {I : Type} [Fintype I] [DecidableEq I]

def deltaPow (B J : CMatrix I) (l : ℕ) := (B+J)^l-B^l

def linearPart (B J : CMatrix I) : ℕ → CMatrix I
  | 0 => 0
  | l+1 => linearPart B J l * B + B^l * J

def remainder (B J : CMatrix I) (l : ℕ) := deltaPow B J l - linearPart B J l

theorem vary (B J : CMatrix I) (l : ℕ) :
    (B+J)^l = B^l + linearPart B J l + remainder B J l := by
  unfold remainder deltaPow
  abel

theorem delta_succ (B J : CMatrix I) (l : ℕ) :
    deltaPow B J (l+1) = deltaPow B J l * (B+J) + B^l * J := by
  rw [deltaPow,deltaPow,pow_succ,pow_succ,sub_mul,mul_add (B^l)]
  abel

@[simp] theorem delta_one (B J : CMatrix I) : deltaPow B J 1 = J := by
  rw [deltaPow,pow_one,pow_one,add_sub_cancel_left]

theorem rem_succ (B J : CMatrix I) (l : ℕ) :
    remainder B J (l+1) = remainder B J l * B + deltaPow B J l * J := by
  rw [remainder,remainder,delta_succ,linearPart,mul_add,sub_mul]
  abel

@[simp] theorem rem_one (B J : CMatrix I) : remainder B J 1 = 0 := by
  simp [remainder,linearPart]

theorem linear_add (B J K : CMatrix I) (l : ℕ) :
    linearPart B (J+K) l = linearPart B J l + linearPart B K l := by
  induction l with
  | zero => simp [linearPart]
  | succ l ih =>
    rw [linearPart,linearPart,linearPart,ih,add_mul,mul_add]
    abel

theorem linear_zero (B : CMatrix I) (l : ℕ) : linearPart B 0 l = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => simp [linearPart,ih]

end

variable {A : Alphabet H} {P : CMatrix H} {D : ℝ}

theorem move_linear (L : Matrix Y X ℂ) (P : CMatrix H) (J : Op H Y Y) (l : ℕ) :
    (spect H L)ᴴ * linearPart (liftOp Y P) J l * spect H L =
      linearPart (liftOp X P) ((spect H L)ᴴ * J * spect H L) l := by
  induction l with
  | zero => simp [linearPart]
  | succ l ih =>
    rw [linearPart,linearPart,← ih,Matrix.mul_add,Matrix.add_mul]
    congr 1
    · simp only [Matrix.mul_assoc,← spect_move L P]
    rw [spect_adj,← Matrix.mul_assoc,spect_move_pow]
    simp only [Matrix.mul_assoc]

namespace Mixed

theorem pure_power (X : Register) (hd : 0 ≤ D) (n : ℕ) :
    Mixed A P D (X := X) (Y := X) n 1 (liftOp X P ^ n) := by
  simpa using (generator (A := A) (P := P) X).pow hd n

theorem nil (X Y : Register) (_hd : 0 ≤ D) :
    Mixed A P D (X := X) (Y := Y) 1 0 0 := by
  simpa only [mul_zero] using of_product (P := P) (D := D) (Product.zero (A := A) Y X 1)

theorem linear {J : Op H X X} (hJ : Product A 1 b J) (hd : 0 ≤ D) {l : ℕ} (hl : 0 < l) :
    Mixed A P D (X := X) (Y := X) l (l*(4*D*b)) (linearPart (liftOp X P) J l) := by
  induction l,hl using Nat.le_induction with
  | base => simpa [linearPart] using of_product (P := P) (D := D) hJ
  | succ l _ ih =>
    rw [linearPart]
    exact (ih.power.add ((pure_power X hd l).letter hJ)).pay (by push_cast; exact le_of_eq (by ring))

end Mixed

end QuantumSwitch.Accuracy.Optimal.Moments
