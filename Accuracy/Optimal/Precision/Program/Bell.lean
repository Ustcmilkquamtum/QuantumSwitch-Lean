import Accuracy.Optimal.Precision.TestControl

/-!
# Resolving the fresh A.Y Bell test and X mark

The isometry includes the normalising factor. The test in the global
statement is unnormalised.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

abbrev Face (k : ℕ) := Fin k × Release k

def insert (k : ℕ) (g : Bit) : Matrix (Face k) (Fin k) ℂ :=
  Matrix.of fun u x => if u.2 = some (g,x,u.1) then bell k else 0

theorem insert_iso [NeZero k] (g : Bit) : (insert k g)ᴴ * insert k g = 1 := by
  ext x y
  by_cases h : x = y <;>
    simp [insert,Matrix.mul_apply,Fintype.sum_prod_type,
      apply_ite star,ite_mul,h,Matrix.one_apply,conj_bell,bell_sq,NeZero.ne k]
  exact Ne.symm h

theorem project_cost [NeZero k] (g : Bit) (v : Face k → ℂ) :
    weight ((insert k g)ᴴ *ᵥ v) ≤ weight v := by
  rw [weight_form,Matrix.conjTranspose_conjTranspose]
  exact testReal_bound (by simp)
    (by rw [Matrix.mul_assoc,← Matrix.mul_assoc (insert k g)ᴴ,insert_iso,Matrix.one_mul]) v

def plain (k : ℕ) (c e : Bit) (D : CMatrix (Fin k)) : CMatrix (Face k) :=
  ∑ m, columnUnit m ⊗ₖ expose (move c e (D ⊗ₖ columnUnit m))

theorem plain_here (c e : Bit) (D : CMatrix (Fin k)) (r u i x y j : Fin k)
    (a b : Bit) :
    plain k c e D (r,some (a,x,i)) (u,some (b,y,j)) =
      if a = c ∧ b = e ∧ r = i ∧ u = j then D x y else 0 := by
  simp [plain,Matrix.sum_apply,expose,move,columnUnit,unitEntry,
    ite_and,ite_mul,mul_ite,Finset.sum_ite_irrel]
  split_ifs <;> grind

theorem insert_here (c e : Bit) (D : CMatrix (Fin k)) (r u i x y j : Fin k)
    (a b : Bit) :
    (insert k c * D * (insert k e)ᴴ) (r,some (a,x,i)) (u,some (b,y,j)) =
      if a = c ∧ b = e ∧ r = i ∧ u = j then (k:ℂ)⁻¹ * D x y else 0 := by
  simp [insert,Matrix.mul_apply,ite_mul,ite_and,apply_ite star,mul_ite,Finset.sum_ite_irrel,
    conj_bell]
  split_ifs <;> first | grind | rw [← bell_sq]; ring

theorem insert_plain (c e : Bit) (D : CMatrix (Fin k)) :
    (k:ℂ)⁻¹ • plain k c e D = insert k c * D * (insert k e)ᴴ := by
  ext ⟨r,_|⟨a,x,i⟩⟩ ⟨u,_|⟨b,y,j⟩⟩
  · simp [plain,expose,insert,Matrix.sum_apply,Matrix.mul_apply]
  · simp [plain,expose,insert,Matrix.sum_apply,Matrix.mul_apply]
  · simp [plain,expose,insert,Matrix.sum_apply,Matrix.mul_apply]
  · rw [Matrix.smul_apply,smul_eq_mul,plain_here,insert_here,mul_ite,mul_zero]

theorem clip_matrix (c e : Bit) (D : CMatrix (Fin k)) (K : ℕ) (B : ℝ) :
    (k:ℂ)⁻¹ • (∑ m, columnUnit m ⊗ₖ aProbe K B c e (D ⊗ₖ columnUnit m)) =
      fee K B • (insert k c * D * (insert k e)ᴴ) := by
  rw [← insert_plain,smul_comm _ ((k:ℂ)⁻¹)]
  congr 1
  ext ⟨r,l⟩ ⟨u,m⟩
  cases l <;> cases m <;>
    simp [plain,Matrix.sum_apply,aProbe,expose,Finset.mul_sum,mul_left_comm]


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
