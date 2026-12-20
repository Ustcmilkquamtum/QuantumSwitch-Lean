import QuantumSwitch.Gaussian.BlockBound

/-! # Coefficient vector for scalar tests of the rotated product map -/

open QIT Matrix MeasureTheory Finset QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
noncomputable section
namespace QuantumSwitch.Gaussian

variable {K R : Type} [Fintype R] [Fintype K]

omit [Fintype R] in
theorem block_mul (W : StiefelArray K R) (A : Matrix K K ℂ) (i : R) :
    opBlock (W * A) i = opBlock W i * A := rfl

def sectionVec {J : Type} (v : J × J → ℂ) (j : J) : J → ℂ := fun i => v (i,j)

theorem section_length {J : Type} [Fintype J] (v : J × J → ℂ) :
    (∑ j, lengthSq (sectionVec v j)) = lengthSq v := by
  simp only [lengthSq,sectionVec,Fintype.sum_prod_type]
  rw [sum_comm]

theorem product_mv (W V : StiefelArray K R) (v : R × R → ℂ) (a b : K) :
    (productMap W V *ᵥ v) (a,b) =
      ∑ j, (opBlock V j * mix W (sectionVec v j)) b a := by
  simp only [Matrix.mulVec,dotProduct,productMap,Fintype.sum_prod_type,
    Matrix.of_apply,Matrix.mul_apply,mix_apply,Finset.mul_sum,Finset.sum_mul,
    sectionVec,opBlock]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => by ring

def tests (W : StiefelArray K R) (A : Matrix K K ℂ)
    (u : K × K → ℂ) (v : R × R → ℂ) : Draw K R :=
  fun z => ((A * mix W (sectionVec v z.1.2)) *ᵥ star (sectionVec u z.1.1)) z.2

variable [DecidableEq R]

theorem test_expand (W : StiefelArray K R) (A : Matrix K K ℂ)
    (u : Vec (K × K)) (v : Vec (R × R)) (x : Draw K R) :
    ⟪u,action (productMap W (array x * A)) v⟫_ℂ =
      ∑ z, x z * tests W A u.ofLp v.ofLp z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,action_apply,dotProduct]
  simp only [Fintype.sum_prod_type,product_mv,block_mul,Matrix.mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_mul,Pi.star_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [tests,Matrix.mulVec,dotProduct,sectionVec,Pi.star_apply,Finset.mul_sum,
    opBlock,Matrix.of_apply,array,Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq K]

omit [DecidableEq R] in
theorem test_length {W : StiefelArray K R} {A : Matrix K K ℂ}
    {b : ℝ} (hw : Controlled W b) (ha : ‖A‖ = 1)
    {u : Vec (K × K)} {v : Vec (R × R)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    lengthSq (tests W A u.ofLp v.ofLp) ≤ b := by
  have h (d : K) (j : R) : lengthSq
      ((A * mix W (sectionVec v.ofLp j)) *ᵥ star (sectionVec u.ofLp d)) ≤
      b * lengthSq (sectionVec v.ofLp j) * lengthSq (sectionVec u.ofLp d) := by
    rw [← Matrix.mulVec_mulVec]
    refine (lengthSq_mv A _).trans ?_
    rw [ha,one_pow,one_mul]
    refine (lengthSq_mv _ _).trans ?_
    rw [star_length]
    exact mul_le_mul_of_nonneg_right (hw _) (lengthSq_nonneg _)
  rw [lengthSq_sum,Fintype.sum_prod_type]
  refine (sum_le_sum fun d _ => sum_le_sum fun j _ => h d j).trans_eq ?_
  simp only [← Finset.sum_mul,← Finset.mul_sum,section_length,unit_length hv,unit_length hu,mul_one]

end QuantumSwitch.Gaussian
