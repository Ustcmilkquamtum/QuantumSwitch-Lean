import QuantumSwitch.Gaussian.Tails
import Accuracy.Lower.Frame.Mollify
import QuantumSwitch.Channels.Entry
import Accuracy.TwoSidedCorrection.OperatorNorm

/-!
# Smooth Gaussian cutoff for the matrix response in A.S2 and A.S3

Write x for an unscaled standard complex Gaussian matrix. The cutoff has
mean at least 1/2. It vanishes outside the operator ball of radius 14√n
and has Lipschitz constant 1/(2√n) for the Euclidean operator norm.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix MeasureTheory Metric QIT Gaussian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def reshape (I : Type) [Fintype I] [DecidableEq I] :
    (I × I → ℂ) ≃L[ℝ] CMatrix I :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := array
    invFun := fun A i => A i.1 i.2
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

omit [Nonempty I] in
@[simp] theorem reshape_apply (x : I × I → ℂ) : reshape I x = array x := rfl

abbrev root (I : Type) [Fintype I] := Real.sqrt (Fintype.card I)

omit [DecidableEq I] in
theorem root_pos (I : Type) [Fintype I] [Nonempty I] : 0 < root I := by
  unfold root
  positivity

theorem gaussian_tail (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    (standard (I × I)).real {x | 8 * root I < ‖array x‖} ≤ 1/2 := by
  have ht := op_tail I I (t := 4 * root I) (by have := root_pos I; positivity)
  rw [← mul_assoc, show (2 : ℝ)*4 = 8 by norm_num, mul_pow,
    show (root I)^2 = (Fintype.card I : ℝ) by exact Real.sq_sqrt (by positivity),
    show 2 * Fintype.card I + 2 * Fintype.card I = 4 * Fintype.card I by omega,
    pow_mul, Real.exp_neg, ← div_eq_mul_inv] at ht
  refine ht.trans ?_
  rw [div_le_iff₀ (Real.exp_pos _)]
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have ha : (9 : ℝ)^4 ≤ (1/2) * (Real.exp 1)^16 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he 16]
  have hb : (1/2 : ℝ)^Fintype.card I ≤ 1/2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) (Fintype.card_pos (α := I))
  refine (pow_le_pow_left₀ (by norm_num) ha _).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans (by
    apply le_of_eq; congr 2; push_cast; ring)

structure Cutoff (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] where
  F : CMatrix I → ℝ
  smooth : ContDiff ℝ 1 F
  lip : LipschitzWith ⟨(2 * root I)⁻¹, by have := root_pos I; positivity⟩ F
  bounds : ∀ A, F A ∈ Set.Icc 0 1
  plateau : ∀ A, ‖A‖ ≤ 8 * root I → F A = 1
  support : ∀ A ∈ tsupport F, ‖A‖ ≤ 14 * root I

theorem cutoff_exists (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Nonempty (Cutoff I) := by
  let _ : MeasurableSpace (CMatrix I) := borel _
  let _ : BorelSpace (CMatrix I) := ⟨rfl⟩
  let _ : MeasureSpace (CMatrix I) := ⟨Measure.addHaar⟩
  let _ : Measure.IsAddHaarMeasure (volume : Measure (CMatrix I)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure Measure.addHaar)
  let S := {A : CMatrix I | ‖A‖ ≤ 8 * root I}
  have hr := root_pos I
  obtain ⟨F,h,hL,hb,hf,hs⟩ := Lower.Frame.smooth_cutoff S
    (show 0 < 2 * root I by positivity)
  refine ⟨⟨F,h,hL,hb,hf,?_⟩⟩
  intro A hA
  have hn : S.Nonempty := ⟨0, by simp [S, hr.le]⟩
  have hd : ‖A‖ - 8 * root I ≤ infDist A S := by
    apply (le_infDist hn).mpr
    intro B hB
    change ‖B‖ ≤ 8 * root I at hB
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le A B]
  exact by linarith [show infDist A S ≤ 3 * (2 * root I) from hs hA]

end QuantumSwitch.Accuracy.Score
