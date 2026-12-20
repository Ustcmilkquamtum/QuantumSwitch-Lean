import Accuracy.Erasure.Physical
import Accuracy.Cut.Ideal

/-! # Rectangular isometry with a coherent private loss register -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Erasure
open Cut Score

variable {T : Register} {I : Type} [Fintype I] [DecidableEq I]
  (V : ReferenceIsometry I T) (e : T) (K L : CMatrix I)

/-- Success occupies the left singleton. The entire right summand is
the private data register transferred on erasure. -/
def ops : Unit ⊕ I → Matrix T I ℂ :=
  Sum.elim (fun _ => V.matrix * K) (fun i => Matrix.single e i (1 : ℂ) * L)

def W : Matrix (T × (Unit ⊕ I)) I ℂ := Matrix.of fun p i => ops V e K L p.2 p.1 i

theorem W_success (x : T) (i : I) : W V e K L (x,Sum.inl ()) i = (V.matrix * K) x i := rfl

theorem W_erasure (x : T) (j i : I) :
    W V e K L (x,Sum.inr j) i = if e = x then L j i else 0 := by
  simp [W,ops,Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul]

theorem data_input : (trial V e K L).data * V.matrix = ops V e K L (.inl ()) := by
  simp [trial,ops,Matrix.mul_assoc,V.isometry]

theorem extra_input : (trial V e K L).extra * V.matrix = 0 := Code.perp_mul V

theorem loss_input (i : I) : (trial V e K L).loss i * V.matrix = ops V e K L (.inr i) := by
  simp [trial,ops,Matrix.mul_assoc,V.isometry]

theorem ops_gram (h : Kᴴ * K + Lᴴ * L = 1) :
    ∑ i, (ops V e K L i)ᴴ * ops V e K L i = 1 := by
  have g : ∑ j, ((trial V e K L).ops j * V.matrix)ᴴ * ((trial V e K L).ops j * V.matrix) = 1 := by
    simp_rw [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul,trial_gram V e K L h,Matrix.one_mul,V.isometry]
  simpa only [Trial.ops,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
    data_input,extra_input,loss_input,Matrix.conjTranspose_zero,Matrix.zero_mul,zero_add] using g

theorem W_isometry (h : Kᴴ * K + Lᴴ * L = 1) : (W V e K L)ᴴ * W V e K L = 1 := by
  rw [← ops_gram V e K L h]
  ext
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,W,
    Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The erasure term contains the transpose of the effect, including
off-diagonal entries in the chosen Bell basis. -/
theorem W_bell :
    (∑ j, pure ((root I : ℂ)⁻¹ • ops V e K L j)) =
      inBell V K + ((Fintype.card I : ℝ)⁻¹ • (Lᴴ * L)ᵀ) ⊗ₖ Matrix.single e e 1 := by
  have hd := data_bell V e K L
  have hl := loss_bell V e K L
  simp only [bell,Matrix.mul_smul,data_input,loss_input] at hd hl
  rw [Fintype.sum_sum_type,Fintype.sum_unique,hd,hl]
  rfl

theorem sqrt_complete (h : (1 - Kᴴ * K).PosDef) :
    Kᴴ * K + (CFC.sqrt (1 - Kᴴ * K))ᴴ * CFC.sqrt (1 - Kᴴ * K) = 1 := by
  rw [sqrt_adjoint,CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg,add_sub_cancel]

end QuantumSwitch.Accuracy.Erasure
