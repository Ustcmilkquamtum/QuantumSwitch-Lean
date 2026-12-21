import Accuracy.Optimal.Shared.Signed.Variance
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! # A common positive square root dominates every compressed block -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Signed
open Moments Gaussian

variable {T X I : Type} [Fintype T] [Fintype X] [DecidableEq X]
  {F : (T × T → ℂ) → CMatrix X} {g : (T × T → ℂ) → ℝ} {K H : CMatrix X}

omit [Fintype X] [DecidableEq X] in
theorem root_integrable (hf : intMat (standard (T × T)) F)
    (hd : intMat (standard (T × T)) (fun x => g x • F x)) (hg : Measurable g)
    (h : ∀ x, 0 ≤ g x) :
    intMat (standard (T × T)) (fun x => Real.sqrt (g x) • F x) := by
  intro i j
  simp only [Matrix.smul_apply] at hd ⊢
  refine ((hf i j).norm.add (hd i j).norm).mono'
    ((hg.sqrt.aestronglyMeasurable).smul (hf i j).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.add_apply,Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (h x)]
  have he : Real.sqrt (g x) ≤ 1+g x := Real.sqrt_le_iff.mpr
    ⟨by linarith [h x],by nlinarith [h x,sq_nonneg (g x)]⟩
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq
    (by rw [add_mul,one_mul])

theorem root_expect (hp : ∀ x, (F x).PosSemidef) (hf : Expect F 1)
    (hd : Expect (fun x => g x • F x) K) (hg : Measurable g)
    (h : ∀ x, 0 ≤ g x) (hle : K ≤ H) :
    ∃ P, Expect (fun x => Real.sqrt (g x) • F x) P ∧ P ≤ CFC.sqrt H := by
  let A := fun x => Real.sqrt (g x) • F x
  let P := meanMat (standard (T × T)) A
  have ha : Expect A P := ⟨root_integrable hf.int hd.int hg h,rfl⟩
  have hP : 0 ≤ P := expect_pos ha fun x => smul_nonneg (Real.sqrt_nonneg _) (hp x).nonneg
  let U := fun x => Real.sqrt (g x) • (1 : CMatrix X)
  have hs : Pᴴ*P ≤ K := variance hp hf ha hd U
    (by intro x; unfold U; rw [Matrix.mul_smul,Matrix.mul_one])
    (by
      intro x
      unfold U
      rw [conjTranspose_smul,conjTranspose_one,star_trivial,Matrix.smul_mul,Matrix.one_mul,
        Matrix.mul_smul,Matrix.mul_one,smul_smul,← sq,Real.sq_sqrt (h x)])
  rw [hP.posSemidef.isHermitian.eq] at hs
  refine ⟨P,ha,?_⟩
  simpa only [CFC.sqrt_mul_self _ hP] using CFC.sqrt_le_sqrt _ _ (hs.trans hle)

variable [Fintype I] [DecidableEq I]

theorem compression (hp : ∀ x, (F x).PosSemidef) (hf : Expect F 1)
    (hd : Expect (fun x => g x • F x) K) (hg : Measurable g)
    (h : ∀ x, 0 ≤ g x) (hle : K ≤ H) {Y : (T × T → ℂ) → CMatrix I}
    {C : CMatrix (X × I)} (hy : Expect (fun x => F x ⊗ₖ Y x) C)
    (hb : ∀ x, ‖Y x‖^4 ≤ g x) :
    Cᴴ * C ≤ CFC.sqrt H ⊗ₖ (1 : CMatrix I) := by
  obtain ⟨P,hP,hs⟩ := root_expect hp hf hd hg h hle
  refine le_trans ?_ (kron_mono_left Matrix.PosSemidef.one hs)
  have ht : Expect (fun x => F x ⊗ₖ (1 : CMatrix I)) 1 := by
    simpa only [Matrix.one_kronecker_one] using hf.right (Y:=I)
  refine variance (fun x => (hp x).kronecker Matrix.PosSemidef.one) ht hy
    (hP.right (Y:=I)) (fun x => (1:CMatrix X) ⊗ₖ Y x) ?_ ?_
  · intro x
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  intro x
  rw [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,
    Matrix.smul_kronecker,← Matrix.kronecker_smul]
  apply kron_mono (hp x)
  rw [← Algebra.algebraMap_eq_smul_one]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (Real.sqrt_nonneg _)
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg).mp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,← sq]
  exact Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hb x)

end QuantumSwitch.Accuracy.Optimal.Shared.Signed
