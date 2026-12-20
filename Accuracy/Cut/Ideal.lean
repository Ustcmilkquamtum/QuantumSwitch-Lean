import Accuracy.Cut.Channel
import Accuracy.Cut.Bell
import Accuracy.Cut.Sheet

/-! # Exact data and erasure reductions of the ideal channel -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {T : Register} {I : Type} [Fintype I] [DecidableEq I]
  (V : ReferenceIsometry I T) (e : T) (K L : CMatrix I)

theorem pure_mul {B X : Type} [Fintype X] (M : Matrix B X ℂ) (P : Matrix X I ℂ) :
    pure (M * P) =
      ((1 : CMatrix I) ⊗ₖ M) * pure P * ((1 : CMatrix I) ⊗ₖ M)ᴴ := by
  ext ⟨i,b⟩ ⟨j,c⟩
  simp [pure, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,ite_mul,
    apply_ite, Finset.mul_sum,Finset.sum_mul,mul_assoc,mul_comm,mul_left_comm]

@[simp] theorem pure_zero {B X : Type} :
    pure (0 : Matrix B X ℂ) = 0 := by ext; simp [pure]

omit [DecidableEq I] in
theorem pure_ket :
    pure ((root I : ℂ)⁻¹ • K) = ket K * (ket K)ᴴ := by
  ext
  simp [pure,ket,kappa,Matrix.mul_apply]

def inBell : CMatrix (I × T) :=
  ((1 : CMatrix I) ⊗ₖ V.matrix) * (ket K * (ket K)ᴴ) * ((1 : CMatrix I) ⊗ₖ V.matrix)ᴴ

def line : CMatrix (I × T) :=
  ((1 : CMatrix I) ⊗ₖ V.matrix) * projector K * ((1 : CMatrix I) ⊗ₖ V.matrix)ᴴ

def ideal : CMatrix (I × T) :=
  inBell V K + code L ⊗ₖ Matrix.single e e 1

theorem data_bell :
    pure ((trial V e K L).data * bell V) = inBell V K := by
  have he : (trial V e K L).data * bell V = V.matrix * ((root I : ℂ)⁻¹ • K) := by
    rw [trial,bell, Matrix.mul_smul, Matrix.mul_assoc,V.isometry, Matrix.mul_one,Matrix.mul_smul]
  rw [he,pure_mul,pure_ket]
  rfl

theorem extra_bell :
    pure ((trial V e K L).extra * bell V) = 0 := by
  rw [trial, bell,Matrix.mul_smul,Code.perp_mul,smul_zero,pure_zero]

theorem loss_bell :
    ∑ i, pure ((trial V e K L).loss i * bell V) =
      code L ⊗ₖ Matrix.single e e 1 := by
  have he (i j : I) (x : T) :
      ((trial V e K L).loss i * bell V) x j =
        if e = x then kappa L j i else 0 := by
    rw [trial, bell, Matrix.mul_smul,Matrix.mul_assoc,V.isometry, Matrix.mul_one]
    simp [kappa,Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul]
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [← kappa_gram]
  simp only [Matrix.sum_apply,pure,Matrix.of_apply,he]
  by_cases hx : e = x
  · subst x
    by_cases hy : e = y
    · subst y; simp [Matrix.mul_apply]
    · simp [hy,Matrix.mul_apply]
  · simp [hx]

theorem reference_ideal (h : Kᴴ * K + Lᴴ * L = 1) :
    reference (channel V e K L h).map (bell V) = ideal V e K L := by
  change reference (MatrixMap.ofKraus (trial V e K L).ops) _ = _
  rw [reference_kraus]
  simp only [Trial.ops, Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
    data_bell,extra_bell,loss_bell,zero_add]
  rfl

theorem gap_split :
    gap V K = (1 : CMatrix I) ⊗ₖ (V.matrix * V.matrixᴴ) - line V K := by
  rw [gap, Matrix.mul_sub, Matrix.mul_one,Matrix.sub_mul,line,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

def Outside (x : T) : Prop := ∀ i, V.matrix x i = 0

theorem outside_mul (x : T) (hx : Outside V x) :
    V.matrixᴴ * Matrix.single x x (1 : ℂ) = 0 := by
  ext i j
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite, show ∀ i, V.matrix x i = 0 from hx]

theorem perp_outside (x : T) (hx : Outside V x) :
    Code.perp V * Matrix.single x x (1 : ℂ) = Matrix.single x x 1 := by
  rw [Code.perp,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,outside_mul V x hx,
    Matrix.mul_zero, sub_zero]

theorem off_ideal (he : Outside V e) :
    (off V * ideal V e K L).trace = (code L).trace := by
  rw [off,ideal,inBell,Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    perp_outside V e he, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Code.perp_mul,Matrix.kronecker_zero, Matrix.zero_mul,
    Matrix.zero_mul,zero_add,Matrix.trace_kronecker,Matrix.trace_single_eq_same,mul_one]

theorem gap_ideal (he : Outside V e) (hk : 0 < (code K).trace.re) :
    gap V K * ideal V e K L = 0 := by
  have hh : (1 - projector K) * ket K = 0 := by
    have hn := Complex.ofReal_ne_zero.mpr hk.ne'
    rw [Matrix.sub_mul,Matrix.one_mul,projector,Matrix.smul_mul,Matrix.mul_assoc,
      ket_gram, Matrix.mul_smul,Matrix.mul_one,inv_smul_smul₀ hn,sub_self]
  let U := (1 : CMatrix I) ⊗ₖ V.matrix
  have h₁ : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,V.isometry, Matrix.one_mul, Matrix.one_kronecker_one]
  have h₂ : Uᴴ * (code L ⊗ₖ Matrix.single e e 1) = 0 := by
    simp only [U,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
      outside_mul V e he,Matrix.kronecker_zero]
  change U * (1-projector K) * Uᴴ *
    (U * (ket K * (ket K)ᴴ) * Uᴴ + code L ⊗ₖ Matrix.single e e 1) = _
  rw [Matrix.mul_add,Matrix.mul_assoc _ Uᴴ,Matrix.mul_assoc _ Uᴴ _,
    h₂,Matrix.mul_zero,add_zero, ← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,
    h₁,Matrix.one_mul,Matrix.mul_assoc, ← Matrix.mul_assoc (1-projector K),
    ← Matrix.mul_assoc (1-projector K),hh]
  simp

end QuantumSwitch.Accuracy.Cut
