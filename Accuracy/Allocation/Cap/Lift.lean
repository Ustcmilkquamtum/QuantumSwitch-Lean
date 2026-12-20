import Accuracy.Allocation.Cap.Compress

/-! # Inserting the untouched flag and tracing it back out -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Cap
open Score

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Insert the flag at a chosen basis value. -/
def put (x : I) : Matrix (Pair I × A) (I × A) ℂ :=
  Matrix.of fun p q => if ((q.1,x),q.2) = p then 1 else 0

theorem put_left (x : I) (B : Type) (M : Matrix (I × A) B ℂ) (i y : I) (a : A) (b : B) :
    (put (A := A) x * M) ((i,y),a) b = if x = y then M (i,a) b else 0 := by
  by_cases h : x = y <;> simp [put,Matrix.mul_apply,Fintype.sum_prod_type,ite_and,ite_mul,h]

theorem put_right (x : I) (B : Type) (M : Matrix B (I × A) ℂ) (i y : I) (a : A) (b : B) :
    (M * (put (A := A) x)ᴴ) b ((i,y),a) = if x = y then M b (i,a) else 0 := by
  by_cases h : x = y <;> simp [put,Matrix.mul_apply,Fintype.sum_prod_type,ite_and,apply_ite,h]

theorem put_slice (B : CMatrix (Pair I × A)) (x : I) (i j : I) (a b : A) :
    ((put (A := A) x)ᴴ * B * put (A := A) x) (i,a) (j,b) = B ((i,x),a) ((j,x),b) := by
  simp [put,Matrix.mul_apply,ite_mul,mul_ite]

theorem lift_sum (M : CMatrix (I × A)) :
    liftX M = ∑ x : I, put (A := A) x * M * (put (A := A) x)ᴴ := by
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩
  simp [liftX,Matrix.sum_apply,put_right,put_left,eq_comm]

theorem lift_pos {M : CMatrix (I × A)} (h : 0 ≤ M) : 0 ≤ liftX M := by
  rw [lift_sum]
  exact Finset.sum_nonneg fun x _ => (h.posSemidef.mul_mul_conjTranspose_same _).nonneg

omit [Fintype I] [Fintype A] in
theorem lift_one : liftX (1 : CMatrix (I × A)) = 1 := by
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩
  by_cases h : x = y <;> simp [liftX,Matrix.one_apply,h]

theorem put_cover :
    ∑ x : I, (put (A := A) x : Matrix (Pair I × A) (I × A) ℂ) * (put (A := A) x)ᴴ = 1 := by
  simpa only [Matrix.mul_one] using (lift_sum (1 : CMatrix (I × A))).symm.trans lift_one

omit [Fintype A] [DecidableEq A] [Fintype I] in
theorem lift_sub (M N : CMatrix (I × A)) : liftX (M-N) = liftX M - liftX N := by
  ext p q
  simp only [liftX,Matrix.of_apply,Matrix.sub_apply]
  split <;> simp

omit [Fintype A] [DecidableEq A] [Fintype I] in
theorem lift_smul (z : ℝ) (M : CMatrix (I × A)) : liftX (z • M) = z • liftX M := by
  ext p q
  simp only [liftX,Matrix.of_apply,Matrix.smul_apply]
  split <;> simp

omit [DecidableEq A] in
theorem lift_mul (M N : CMatrix (I × A)) : liftX (M*N) = liftX M * liftX N := by
  ext ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩
  by_cases h : x = y <;>
    simp [liftX,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite,h]

theorem lift_clip {M : CMatrix (I × A)} (h : 0 ≤ M) : clip (liftX M) = liftX (clip M) := by
  have h₁ : liftX (1+M) = 1 + liftX M := by
    ext p q
    rw [← lift_one (I := I) (A := A)]
    simp only [liftX,Matrix.of_apply,Matrix.add_apply]
    split <;> simp
  have h₂ := congrArg liftX (Score.mul_inv (shifted h))
  rw [lift_mul,h₁,lift_one] at h₂
  have h₃ : (1 + liftX M)⁻¹ = liftX ((1+M)⁻¹) := by
    calc
      _ = (1 + liftX M)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = liftX ((1+M)⁻¹) := by
        conv_lhs => rhs; rw [← h₂]
        rw [← Matrix.mul_assoc,Score.inv_mul (shifted (lift_pos h)),Matrix.one_mul]
  rw [clip,clip,lift_sub,lift_one,h₃]

end QuantumSwitch.Accuracy.Allocation.Cap
