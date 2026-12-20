import Accuracy.Score.Polar.Volume
import Accuracy.Score.Wirtinger.Interior
import Accuracy.Score.Polar.Density

/-! # Affine Hermitian coordinates on the test interval -/

open Matrix QIT MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ENNReal ContDiff
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Polar

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}

def shift (p : ℝ) (C : Herm I) : Herm I :=
  p⁻¹ • (1 - C - (3 * p / 2) • (1 : Herm I))

def fromH (p : ℝ) (H : Herm I) : Herm I :=
  1 - (3 * p / 2) • (1 : Herm I) + (-p) • H

theorem fromH_shift (hp : 0 < p) (C : Herm I) : fromH p (shift p C) = C := by
  rw [fromH,shift,neg_smul,smul_inv_smul₀ hp.ne']
  abel

theorem shift_fromH (hp : 0 < p) (H : Herm I) : shift p (fromH p H) = H := by
  rw [shift,fromH,neg_smul,show (1 : Herm I) - (1 - (3 * p / 2) • (1 : Herm I) + -(p • H)) -
    (3 * p / 2) • (1 : Herm I) = p • H by abel,inv_smul_smul₀ hp.ne']

theorem shift_smooth (p : ℝ) : ContDiff ℝ ∞ (shift (I := I) p) := by
  unfold shift
  fun_prop

theorem fromH_smooth (p : ℝ) : ContDiff ℝ ∞ (fromH (I := I) p) := by
  unfold fromH
  fun_prop

theorem flat_affine (η : Measure (Herm I)) [IsAddHaarMeasure η] (hp : 0 < p) :
    IsAddHaarMeasure (η.map (fromH p)) := by
  let L := LinearEquiv.smulOfNeZero ℝ (↥(Herm I)) (-p) (neg_ne_zero.mpr hp.ne')
  let Y := (1 : Herm I) - (3 * p / 2) • (1 : Herm I)
  have hL : IsAddHaarMeasure (η.map L) := L.toContinuousLinearEquiv.isAddHaarMeasure_map _
  have hh : η.map (fromH p) = η.map L := by
    change η.map ((Y + ·) ∘ L) = _
    have hy : Measurable (Y + ·) := (continuous_const.add continuous_id).measurable
    have hl : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
    rw [← Measure.map_map hy hl, map_add_left_eq_self]
  rwa [hh]

theorem shift_bounds (hp : 0 < p) (C : Herm I) (hs : ‖shift p C‖ ≤ 7/16) :
    (17 * p / 16) • (1 : CMatrix I) ≤ 1 - C.val ∧
    1 - C.val ≤ (31 * p / 16) • (1 : CMatrix I) := by
  let H := shift p C
  have hh : H.val.IsHermitian := H.property
  have hu : ‖(16/7:ℝ) • H.val‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    change (16/7:ℝ) * ‖shift p C‖ ≤ 1
    linarith
  have hht : ((16/7:ℝ) • H.val).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,hh.eq]
  obtain ⟨hl,hr⟩ := interval hht hu
  have hl' := smul_le_smul_of_nonneg_left hl (by positivity : 0 ≤ 7*p/16)
  have hr' := smul_le_smul_of_nonneg_left hr (by positivity : 0 ≤ 7*p/16)
  rw [smul_neg,smul_smul,show 7*p/16 * (16/7) = p by ring] at hl'
  rw [smul_smul,show 7*p/16 * (16/7) = p by ring] at hr'
  have he : 1 - C.val = (3*p/2) • (1 : CMatrix I) + p • H.val := by
    change _ = (3*p/2) • (1:CMatrix I) + p • p⁻¹ •
      ((1:CMatrix I) - C.val - (3*p/2) • (1:CMatrix I))
    rw [smul_inv_smul₀ hp.ne']
    abel
  rw [he]
  constructor
  · refine le_trans ?_ (add_le_add_right hl' _)
    rw [← sub_eq_add_neg, ← sub_smul, show 3*p/2 - 7*p/16 = 17*p/16 by ring]
  refine (add_le_add_right hr' _).trans ?_
  rw [← add_smul, show 3*p/2 + 7*p/16 = 31*p/16 by ring]

theorem shift_cone (hp : 0 < p) (hq : p ≤ 1/4) {C : Herm I} (hs : ‖shift p C‖ ≤ 7/16) :
    C ∈ cone I := by
  have h : 1 - C.val ≤ (1/2:ℝ) • (1 : CMatrix I) :=
    (shift_bounds hp C hs).2.trans (smul_le_smul_of_nonneg_right
      (by linarith : 31*p/16 ≤ 1/2) zero_le_one)
  have hh := sub_le_sub_left h (1 : CMatrix I)
  rw [sub_sub_cancel] at hh
  apply positive_definite (p := (1/2:ℝ)) (by norm_num)
  refine le_trans ?_ hh
  rw [le_sub_iff_add_le, ← add_smul, show (1:ℝ)/2 + 1/2 = 1 by norm_num, one_smul]

def H (p : ℝ) (K : CMatrix I) := shift p (gram K)

theorem H_smooth (p : ℝ) : ContDiff ℝ ∞ (H (I := I) p) := by
  have hg : ContDiff ℝ ∞ (gram (I := I)) := by
    let R := (realPart (A := CMatrix I)).toContinuousLinearMap
    have he : gram (I := I) = fun K => R (Kᴴ * K) :=
      funext fun K => (selfAdjoint.realPart_coe (x := gram K)).symm
    rw [he]
    exact R.contDiff.comp ((Wirtinger.adjoint I).contDiff.mul contDiff_id)
  exact (shift_smooth p).comp hg

theorem H_interval [Nonempty I] (hp : 0 < p) (hq : p ≤ 1/4)
    {K : CMatrix I} (hs : ‖H p K‖ ≤ 7/16) :
    IsUnit K ∧ Wirtinger.Interior p K ∧ ∃ L, Test p K L := by
  have hc := shift_cone hp hq (C := gram K) hs
  have hi := shift_bounds hp (gram K) hs
  let E := (1 : CMatrix I) - Kᴴ * K
  have hl : p • (1 : CMatrix I) ≤ E :=
    (smul_le_smul_of_nonneg_right (by linarith : p ≤ 17*p/16) zero_le_one).trans hi.1
  have hu : E ≤ (2*p) • (1 : CMatrix I) :=
    hi.2.trans (smul_le_smul_of_nonneg_right (by linarith : 31*p/16 ≤ 2*p) zero_le_one)
  have he : (CFC.sqrt E)ᴴ * CFC.sqrt E = E := by
    rw [sqrt_adjoint,CFC.sqrt_mul_sqrt_self _ (positive_definite hp hl).posSemidef.nonneg]
  refine ⟨Wirtinger.gram_unit (show (gram K).val.PosDef from hc).isUnit,hi,
    CFC.sqrt E,CFC.sqrt_nonneg _,?_,?_,?_⟩
  · rwa [he]
  · rwa [he]
  · rw [he]; unfold E; rw [sub_sub_cancel]

end QuantumSwitch.Accuracy.Score.Polar
