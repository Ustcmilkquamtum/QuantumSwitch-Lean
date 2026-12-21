import Accuracy.Optimal.Moments.SymbolNorm
import Accuracy.Optimal.Moments.AverageMass

/-! # Embedding a tape column into the common coefficient coordinates -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n m q : ℕ} [NeZero k] {c e : Bit} {v w : Fin k → ℂ}
  {X Y : Register} {L : Layers} {a : L.Rows (Data k)}
  {A B r ℓ : ℝ}

variable {I F J : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] [Fintype J]

def stow (X : Register) (F : Type) [DecidableEq F] (B : CMatrix I) :=
  liftOp X ((1 : CMatrix F) ⊗ₖ B)

omit [Fintype I] [DecidableEq I] [Fintype F] in
theorem stow_add (X : Register) (A B : CMatrix I) :
    stow X F (A+B) = stow X F A + stow X F B := by
  simp only [stow,liftOp,Matrix.kronecker_add]

omit [Fintype I] [DecidableEq I] [Fintype F] in
theorem stow_scale (X : Register) (A : CMatrix I) (z : ℂ) :
    stow X F (z • A) = z • stow X F A := by
  simp only [stow,liftOp,Matrix.kronecker_smul]

omit [Fintype I] [DecidableEq I] [Fintype F] in
theorem stow_sum (X : Register) (A : J → CMatrix I) :
    stow X F (∑ j, A j) = ∑ j, stow X F (A j) := by
  ext
  simp [stow,liftOp,Matrix.sum_apply,Finset.mul_sum]

omit [DecidableEq I] in
theorem stow_mul (X : Register) (A B : CMatrix I) :
    stow X F (A*B) = stow X F A * stow X F B := by
  simp only [stow,← lift_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul]

omit [Fintype I] [Fintype F] in
theorem stow_one (X : Register) : stow X F (1 : CMatrix I) = 1 := by
  rw [stow,Matrix.one_kronecker_one,lift_one]

omit [Fintype I] [Fintype F] in
theorem stow_sub (X : Register) (A : CMatrix I) : stow X F (1-A) = 1 - stow X F A := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ A,stow_add,stow_one,stow_scale,neg_one_smul,sub_eq_add_neg]

omit [DecidableEq I] in
theorem stow_bound {A : CMatrix I} (h : Bound r A) : Bound r (stow X F A) :=
  h.tensor_left.tensor_left

omit [DecidableEq I] in
theorem mass_tensor (A : J → CMatrix I) (m : ℕ) (ξ : F × I → ℂ) :
    Column.mass (fun j => (1 : CMatrix F) ⊗ₖ A j) m ξ =
      ∑ z, Column.mass A m (fun i => ξ (z,i)) := by
  induction m generalizing ξ with
  | zero => exact weight_prod _
  | succ m ih =>
    simp only [Column.mass_succ,ih]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext i
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

omit [DecidableEq I] in
theorem mass_stow (A : J → CMatrix I) (m : ℕ) (ξ : X × F × I → ℂ) :
    Column.mass (fun j => stow X F (A j)) m ξ =
      ∑ y, ∑ z, Column.mass A m (fun i => ξ (y,z,i)) := by
  unfold stow liftOp
  rw [mass_tensor]
  exact Finset.sum_congr rfl fun _ _ => mass_tensor _ _ _

omit [DecidableEq I] in
theorem stow_at (A : CMatrix I) (ξ : X × F × I → ℂ) (y : X) (z : F) :
    (fun i => (stow X F A *ᵥ ξ) (y,z,i)) = A *ᵥ (fun i => ξ (y,z,i)) := by
  funext i
  simp [stow,liftOp,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

def bundle (q : ℕ) (X : Register) (F : Type) [DecidableEq F]
    (c e : Bit) (v : Fin k → ℂ) (Z : CMatrix (Fin k)) (x : Fin k) :=
  stow X F (symbol q c e v Z x)

end QuantumSwitch.Accuracy.Optimal.Moments
