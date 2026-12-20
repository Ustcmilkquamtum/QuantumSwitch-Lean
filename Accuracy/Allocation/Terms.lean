import Accuracy.Allocation.Projection
import Accuracy.Allocation.Cap.Lift

/-! # Orthogonality of the three predicted output sectors -/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation
open Score

variable {A B : Type} [Fintype A] [Fintype B]
  {I : Type} [Fintype I] [DecidableEq I] {T : Register} {m : ℕ}

theorem expect_add {X Y : Matrix A B ℂ} (hx : X * Yᴴ = 0) (M : CMatrix A) :
    expect M (X + Y) = expect M X + expect M Y := by
  have hy := congrArg Matrix.conjTranspose hx
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] at hy
  simp only [expect,pair,Matrix.mul_assoc,Matrix.conjTranspose_add,
    Matrix.add_mul,Matrix.mul_add,hx,hy,Matrix.mul_zero,
    add_zero,zero_add,Matrix.trace_add,Complex.add_re]

theorem expect_smul (M : CMatrix A) (X : Matrix A B ℂ) (w : ℝ) :
    expect M ((w : ℂ) • X) = w^2 * expect M X := by
  rw [expect,pair,expect,pair,real_smul,Matrix.conjTranspose_smul,star_trivial,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,real_trace_smul,sq]

theorem expect_one [DecidableEq A] (X : Matrix A B ℂ) : expect 1 X = mass X := by
  rw [expect,pair,Matrix.one_mul,mass]

omit [DecidableEq I] in
theorem data_rest (C : Layout I T) (b : Fin 2) (c : Color) (A : Data I m) (B : Rest I m) :
    dataTerm C b c A * (restTerm C b B)ᴴ = 0 := by
  ext p q
  rw [Matrix.mul_apply,Finset.sum_eq_single (b,C.D c p.1)]
  · simp [restTerm,Layout.D,Layout.s]
  · intro y _ hy; simp [dataTerm,hy]
  simp

omit [DecidableEq I] in
theorem data_flag (C : Layout I T) (b : Fin 2) (c : Color) (A : Data I m) (G : Flag I m) :
    dataTerm C b c A * (flagTerm C c G)ᴴ = 0 := by
  ext p q
  rw [Matrix.mul_apply,Finset.sum_eq_single (b,C.D c p.1)]
  · simp [flagTerm,Layout.D,Layout.E]
  · intro y _ hy; simp [dataTerm,hy]
  simp

omit [DecidableEq I] in
theorem rest_flag (C : Layout I T) (b : Fin 2) (c : Color) (B : Rest I m) (G : Flag I m) :
    restTerm C b B * (flagTerm C c G)ᴴ = 0 := by
  ext p q
  rw [Matrix.mul_apply,Finset.sum_eq_single (b,C.s)]
  · simp [flagTerm,Layout.s,Layout.E]
  · intro y _ hy; simp [restTerm,hy]
  simp

omit [Fintype I] [DecidableEq I] in
theorem rest_mul (C : Layout I T) (b : Fin 2) (B : Rest I m) :
    restTerm C b B * (restTerm C b B)ᴴ = B * Bᴴ := by
  ext p q
  simp [restTerm,Matrix.mul_apply,ite_mul]

theorem data_mul (C : Layout I T) (b : Fin 2) (c : Color) (A : Data I m) :
    dataTerm C b c A * (dataTerm C b c A)ᴴ =
      (Fintype.card I : ℂ)⁻¹ • ((1 : CMatrix I) ⊗ₖ (A * Aᴴ)) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  by_cases h : i = j
  · subst j
    simp [dataTerm,Matrix.mul_apply,ite_mul]
    rw [show (starRingEnd ℂ) (bellScale I) = bellScale I from Test.bell_real]
    rw [← Test.bell_square]
    ring
  · rw [Matrix.mul_apply,Finset.sum_eq_single (b,C.D c i)]
    · simp [dataTerm,Layout.D,h]
    · intro y _ hy; simp [dataTerm,hy]
    simp

theorem flag_mul (C : Layout I T) (c : Color) (G : Flag I m) :
    flagTerm C c G * (flagTerm C c G)ᴴ =
      ∑ x : I, (Cap.put x)ᴴ * (G * Gᴴ) * Cap.put x := by
  ext ⟨i,w⟩ ⟨j,v⟩
  rw [Matrix.sum_apply]
  simp only [Cap.put_slice]
  simp only [Matrix.mul_apply,flagTerm,Matrix.of_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp [Layout.E, apply_ite (starRingEnd ℂ)]

theorem expect_data (M : CMatrix (I × Words m (Letter I))) (C : Layout I T)
    (b : Fin 2) (c : Color) (A : Data I m) :
    expect M (dataTerm C b c A) = expect (averaged M) A := by
  rw [expect,pair,Matrix.mul_assoc,data_mul,Matrix.mul_smul,expect,pair,averaged,Matrix.mul_assoc,
    Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_smul,partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right]
  rfl

omit [DecidableEq I] in
theorem expect_rest (M : CMatrix (I × Words m (Letter I))) (C : Layout I T)
    (b : Fin 2) (B : Rest I m) :
    expect M (restTerm C b B) = expect M B := by
  rw [expect,pair,Matrix.mul_assoc,rest_mul,expect,pair,Matrix.mul_assoc]

theorem expect_flag (M : CMatrix (I × Words m (Letter I))) (C : Layout I T)
    (c : Color) (G : Flag I m) :
    expect M (flagTerm C c G) = expect (liftX M) G := by
  rw [expect,pair,Matrix.mul_assoc,flag_mul,expect,pair,Matrix.mul_assoc,Cap.lift_sum,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end QuantumSwitch.Accuracy.Allocation
