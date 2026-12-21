import Accuracy.Optimal.Moments.Link
import Accuracy.Optimal.Moments.Selected

/-! # Fresh selected records and cancellation of a single transfer -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

theorem kron_sum {I J K T : Type} (s : Finset I) (f : I → Matrix J K ℂ)
    (A : CMatrix T) : (∑ i ∈ s, f i) ⊗ₖ A = ∑ i ∈ s, (f i ⊗ₖ A) := by
  ext
  simp only [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

namespace Axes
variable (u : Axes k)

def port (c : Bit) : Matrix (Release k) (Fin k) ℂ := u.embed * inc k c

theorem port_entry (c : Bit) (r : Release k) (i : Fin k) : u.port c r i = u.embed r (c,i) := by
  simp [port,inc,Matrix.mul_apply,mul_ite]

theorem port_bound (c : Bit) : Bound 1 (u.port c) := by
  have h : (u.port c)ᴴ * u.port c = 1 := by
    rw [port,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc u.embedᴴ,
      u.isometry,Matrix.one_mul,inc_gram]
  intro v
  have he := adjoint_pair (u.port c)ᴴ v (u.port c *ᵥ v)
  rw [Matrix.conjTranspose_conjTranspose,Matrix.mulVec_mulVec,h,Matrix.one_mulVec,
    overlap_self,overlap_self,Complex.ofReal_inj] at he
  rw [one_mul,he]

theorem port_unit (c e : Bit) (i j : Fin k) :
    u.unitOp (c,i) (e,j) = u.port c * Matrix.single i j (1:ℂ) * (u.port e)ᴴ := by
  ext r s
  simp [unitOp_entry,Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,mul_ite,port_entry]

def markStep (W : Type) [DecidableEq W] (c e : Bit) (i j : Fin k) :=
  u.unitOp (c,i) (e,j) ⊗ₖ (1 : CMatrix W)

def markProj (W : Type) [DecidableEq W] := u.select ⊗ₖ (1 : CMatrix W)

theorem mark_eq (W : Register) (c e : Bit) (i j : Fin k) :
    u.markStep W c e i j = (u.port c ⊗ₖ (1 : CMatrix W)) * matrixUnits W i j *
      (u.port e ⊗ₖ (1 : CMatrix W))ᴴ := by
  rw [markStep,port_unit,matrixUnits,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,one_mul,one_mul]

theorem mark_supported (W : Register) (c e : Bit) (i j : Fin k) :
    Supported (u.markProj W) (u.markStep W c e i j) := by
  constructor <;> rw [markProj,markStep,← Matrix.mul_kronecker_mul,one_mul] <;> simp [unitOp]

theorem mark_adj (W : Type) [DecidableEq W] : (u.markProj W)ᴴ = u.markProj W := by
  rw [markProj,Matrix.conjTranspose_kronecker,u.select_adjoint,Matrix.conjTranspose_one]

theorem mark_sq (W : Type) [Fintype W] [DecidableEq W] :
    u.markProj W * u.markProj W = u.markProj W := by
  rw [markProj,← Matrix.mul_kronecker_mul,u.select_sq,one_mul]

end Axes

namespace Slot
variable (S : Slot k X Y) (u : Axes k)

theorem pull_single (r s : Release k) (x y : X) :
    (S.preᴴ * (Matrix.single r s (1:ℂ) ⊗ₖ (1 : CMatrix S.Wire)) * S.pre) x y =
      ((S.record r)ᴴ * S.record s) x y := by
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply,Matrix.single_apply,Matrix.one_apply,record,Fintype.sum_prod_type,
    ite_and,ite_mul,mul_ite,Finset.sum_ite_irrel]

theorem test_pull {c e : Bit} (hne : c ≠ e) (h : S.Incoherent) (i j : Fin k) :
    S.preᴴ * u.markStep S.Wire c e i j * S.pre = 0 := by
  have he : u.unitOp (c,i) (e,j) = ∑ x : Fin k, ∑ y : Fin k, (u.dir c x * conj (u.dir e y)) •
      Matrix.single (some (c,x,i) : Release k) (some (e,y,j) : Release k) (1:ℂ) := by
    ext r s
    rcases r with _|⟨a,z,t⟩ <;> rcases s with _|⟨b,w,v⟩ <;>
      simp [Axes.unitOp_entry,Matrix.sum_apply,Matrix.single_apply,ite_and,
        mul_ite,ite_mul,Finset.sum_ite_irrel,apply_ite (starRingEnd ℂ),eq_comm]
    split_ifs <;> grind
  have hz (x y : Fin k) : (S.record (some (c,x,i)))ᴴ * S.record (some (e,y,j)) = 0 := by
    fin_cases c <;> fin_cases e
    · exact (hne rfl).elim
    · exact h.zero _ _
    · exact h.flip _ _
    · exact (hne rfl).elim
  ext
  simp only [Axes.markStep,he,kron_sum,Matrix.smul_kronecker,Matrix.mul_sum,
    Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,Matrix.smul_apply,
    S.pull_single,hz,Matrix.zero_apply,smul_zero,Finset.sum_const_zero]

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
