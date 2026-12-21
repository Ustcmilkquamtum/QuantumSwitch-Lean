import Accuracy.Optimal.Shared.Good.View

/-! # Uniform directional weights imply a first-row cutoff for arbitrary inputs -/

open Matrix QIT Function
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Good
open Lower Lower.Frame Moments TapeLayout ColumnSite

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k q : ℕ}

open Precision

theorem mean_cut [NeZero k] {Y : Type} [Fintype Y] [DecidableEq Y]
    (L : CMatrix (Tape k q) →ₗ[ℝ] CMatrix Y) (hl : Monotone L)
    (F : RowRule (Fin k) q) {h : ℕ} (hh : 0 < h) (b : Bit)
    {θ D : ℝ} (ht : 0 ≤ θ)
    (hc : ∀ v : Fin k → ℂ, weight v = 1 →
      L (power q (test b v (Real.exp θ - 1))) ≤ D • 1) :
    L (1 - cut k q (h-1) b) ≤ (symDimension k h * Real.exp (-θ*h)*D) • 1 := by
  apply (hl (cut_tail F hh b ht)).trans
  simp only [map_smul,map_sum]
  rw [mul_smul _ D]
  apply smul_le_smul_of_nonneg_left _ (mul_nonneg
    (symDimension_pos (NeZero.pos k) h).le (Real.exp_pos _).le)
  refine (Finset.sum_le_sum fun j _ => smul_le_smul_of_nonneg_left
    (hc (F.sample j) (rule_unit F j)) (F.weight_nonneg j)).trans_eq ?_
  rw [← Finset.sum_smul,F.weight_sum,one_smul]

variable {K R : ℕ} [NeZero k] [NeZero K]
  (S : Setting k K q R) (a : Fin q → Option (Tag K)) (isA : Bool) (b : Bit)
  (hside : isA = true ∨ b = 1)

theorem image_monotone :
    Monotone ((compress ((S.protocol a).write (S.init a))).comp
      (view (S.identify a) isA)) :=
  fun _ _ h => Iso.back_mono _ (view_mono _ _ h)

include hside

theorem image_bound {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) {D : ℝ}
    (hd : Real.exp (Fintype.card (Key K) * (6*η*R)) ≤ D)
    (v : Fin k → ℂ) (hv : weight v = 1) :
    ((compress ((S.protocol a).write (S.init a))).comp (view (S.identify a) isA))
      (power q (test b v η)) ≤ D • 1 := by
  rw [LinearMap.comp_apply,view_power]
  apply le_trans _ (smul_le_smul_of_nonneg_right hd zero_le_one)
  apply archive_le S a hv ha hb (b:=b)
  · split
    · exact le_rfl
    exact test_one _ hv ha
  · split
    · exact test_one _ hv ha
    next h => rw [hside.resolve_left h]
  · split
    · exact zero_le_one.trans (test_one _ hv ha)
    exact zero_le_one
  · split
    · exact zero_le_one
    exact zero_le_one.trans (test_one _ hv ha)

theorem image_cut (F : RowRule (Fin k) q) {h : ℕ} (hh : 0 < h)
    {θ D : ℝ} (ht : 0 ≤ θ) (he : Real.exp θ - 1 ≤ 1/4)
    (hd : Real.exp (Fintype.card (Key K) * (6*(Real.exp θ-1)*R)) ≤ D) :
    Iso.back ((S.protocol a).write (S.init a))
      (view (S.identify a) isA (1 - cut k q (h-1) b)) ≤
      (symDimension k h * Real.exp (-θ*h)*D) • 1 :=
  mean_cut _ (image_monotone S a isA) F hh b ht
    (image_bound S a isA b hside (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)) he hd)

end QuantumSwitch.Accuracy.Optimal.Shared.Good
