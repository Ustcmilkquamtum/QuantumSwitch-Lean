import Accuracy.Optimal.Moments.GeneratorBlock
import Accuracy.Optimal.Moments.Compression
import Accuracy.Optimal.Moments.Instances

/-! # A diagonal column on an exact number of sites -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {T X Y : Type} [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {n : ℕ}

theorem positive_square {A : CMatrix X} (ha : A.PosSemidef)
    (v : X × Y → ℂ) :
    weight ((A ⊗ₖ (1 : CMatrix Y)) *ᵥ v) ≤ ‖A‖ * energy (A ⊗ₖ (1 : CMatrix Y)) v := by
  let R := CFC.sqrt A
  have he : Rᴴ * R = A := by
    rw [show Rᴴ = R from (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have hb : Bound ‖A‖ Rᴴ := by
    have h := Bound.of_norm Rᴴ
    rw [Matrix.l2_opNorm_conjTranspose,sq,← Matrix.l2_opNorm_conjTranspose_mul_self,he] at h
    exact h
  have hh : (R ⊗ₖ (1 : CMatrix Y))ᴴ * (R ⊗ₖ (1 : CMatrix Y)) =
      A ⊗ₖ (1 : CMatrix Y) := by
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      he,one_mul]
  rw [← hh,energy_gram,← Matrix.mulVec_mulVec,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  exact hb.tensor_right _

variable (v : Words n T × X → ℂ)

def fixedPort (j : T) (p : (T × Words n T) × X) := if p.1.1 = j then v (p.1.2,p.2) else 0

theorem aligned_entry (j i : T) (w : Words n T) (x : X) :
    ((aligned T n ⊗ₖ (1 : CMatrix X)) *ᵥ fixedPort v j) ((i,w),x) =
      (letters n X (Matrix.single i j 1) *ᵥ v) (w,x) := by
  simp [letters_def,aligned,fixedPort,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    mul_ite,Finset.sum_ite_irrel]

theorem aligned_mass (j : T) :
    weight ((aligned T n ⊗ₖ (1 : CMatrix X)) *ᵥ fixedPort v j) =
      ∑ i, weight (letters n X (Matrix.single i j 1) *ᵥ v) := by
  simp only [weight,Fintype.sum_prod_type,aligned_entry]

theorem aligned_inner (j : T) :
    energy (aligned T n ⊗ₖ (1 : CMatrix X)) (fixedPort v j) =
      energy (letters n X (Matrix.single j j 1)) v := by
  simp only [energy,overlap,Fintype.sum_prod_type,aligned_entry,fixedPort]
  simp [apply_ite (starRingEnd ℂ),ite_mul,Finset.sum_ite_irrel]

theorem letters_trace (T X : Type) [Fintype T] [DecidableEq T] [DecidableEq X] (n : ℕ) :
    ∑ i : T, letters n X (Matrix.single i i 1) =
      (n:ℝ) • (1 : CMatrix (Words n T × X)) := by
  have h : ∑ i : T, Matrix.single i i (1:ℂ) = 1 := by
    ext
    simp [Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply,ite_and,eq_comm]
  have he (s : Fin n) : atSite s (1 : CMatrix T) = 1 := by
    simp [atSite,Words.tensor_one]
  rw [← map_sum,h,letters_def,collectiveOp]
  simp [he,Matrix.smul_kronecker,
    ← Complex.coe_smul,← Nat.cast_smul_eq_nsmul ℂ]

theorem whole_column [Nonempty T] :
    (∑ j, ∑ i, weight (letters n X (Matrix.single i j 1) *ᵥ v)) ≤
      (Fintype.card T + (n:ℝ)) * n * weight v := by
  have ha : (aligned T n).PosSemidef := by
    rw [aligned_eq,← Complex.ofReal_natCast,Complex.coe_smul]
    exact (Young.Bell.Γ_nonneg n).smul (by positivity)
  have he : ∑ j : T, energy (letters n X (Matrix.single j j 1)) v = (n:ℝ) * weight v := by
    rw [← energy_one v,← energy_scalar,← letters_trace T X]
    simp only [energy,Matrix.sum_mulVec,overlap_sum_right,Complex.re_sum]
  rw [mul_assoc,← he,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← aligned_mass,← aligned_inner]
  apply (positive_square ha _).trans
  exact mul_le_mul_of_nonneg_right (aligned_norm T n)
    (((ha.kronecker (Matrix.PosSemidef.one (n := X))).dotProduct_mulVec_nonneg _).1)

end QuantumSwitch.Accuracy.Optimal.Moments
