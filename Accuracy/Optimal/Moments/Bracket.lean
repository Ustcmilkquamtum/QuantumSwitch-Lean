import Accuracy.Optimal.Moments.Alphabet

/-! # Commuting the interference operator through a product -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def bracket (P : CMatrix H) (T : Op H Y X) := liftOp Y P * T - T * liftOp X P

variable {A : Alphabet H} {T : Op H Y X} {R : Op H Z Y} {P : CMatrix H}

omit [DecidableEq H] in
theorem bracket_mul (P : CMatrix H) (R : Op H Z Y) (T : Op H Y X) :
    bracket P (R*T) = bracket P R * T + R * bracket P T := by
  simp only [bracket,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

theorem bracket_spect (P : CMatrix H) (L : Matrix Y X ℂ) :
    bracket P (X := X) (Y := Y) (spect H L) = 0 := sub_eq_zero.mpr (spect_move L P).symm

omit [DecidableEq H] in
theorem bracket_adjoint (P : CMatrix H) (T : Op H Y X) :
    (bracket P T)ᴴ = -bracket Pᴴ Tᴴ := by
  rw [bracket,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    lift_adj,lift_adj,bracket,neg_sub]

theorem Product.neg (h : Product A p a T) : Product A p a (-T) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_smul] using h.scale (-1)

theorem Product.zero (Y X : Register) (p : ℕ) :
    Product A (X := X) (Y := Y) p 0 0 := by
  have h : Bound ((0:ℝ)^2) (0 : Matrix Y X ℂ) := by
    intro v
    simp [weight]
  have h' := Product.single (A := A) (Y := Y) (X := X) _ le_rfl h
  simpa only [spect,Matrix.zero_kronecker] using h'.extend (Nat.zero_le p)

structure Interference (A : Alphabet H) (k : ℕ) (P : CMatrix H) : Prop where
  symm : Pᴴ = P
  comm : ∀ {X Y : Register} {a : ℝ} {T : Op H Y X}, A.atom a T →
    Product A 2 (8/k*a) (bracket P T)

theorem Interference.push (h : Interference A k P) (hT : Product A p a T) :
    Product A (p+1) (p*(8/(k:ℝ))*a) (bracket P T) := by
  induction hT with
  | id =>
    rw [bracket,Matrix.mul_one,Matrix.one_mul,sub_self,Nat.cast_zero,zero_mul,zero_mul]
    exact Product.zero _ _ _
  | out ht L hb hL ih =>
    rw [bracket_mul,bracket_spect,Matrix.zero_mul,zero_add,mul_left_comm]
    exact ih.out L hb hL
  | @push Y Z p a b T R ht hR ih =>
    rw [bracket_mul,show ((p+1:ℕ):ℝ)*(8/(k:ℝ))*(b*a) = (8/(k:ℝ)*b)*a+b*(p*(8/(k:ℝ))*a) by
      push_cast; ring]
    apply Product.plus
    · exact ((h.comm hR).mul ht).extend (by omega)
    exact ih.push hR
  | plus _ _ ih ig =>
    rw [bracket,Matrix.mul_add,Matrix.add_mul,add_sub_add_comm,mul_add]
    exact ih.plus ig
  | scale _ z ih =>
    rw [bracket,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,mul_left_comm]
    exact ih.scale z
  | enlarge _ he ih => exact ih.enlarge (mul_le_mul_of_nonneg_left he (by positivity))
  | pad ht ih =>
    apply ih.pad.enlarge
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by push_cast; linarith) (by positivity)) ht.pos

end QuantumSwitch.Accuracy.Optimal.Moments
