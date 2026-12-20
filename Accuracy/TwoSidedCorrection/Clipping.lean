import Accuracy.TwoSidedCorrection.OperatorNorm
import Mathlib.Tactic.FunProp

/-!
# Spectral clipping in (105)–(106)

The same scalar clipping function is used on the entire space. We prove
the bias and squared-error inequalities around both eigenvalues 0 and 1.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

def clip (x : ℝ) : ℝ := max (-2) (min x 2)

@[fun_prop]
theorem clip_continuous : Continuous clip := by unfold clip; fun_prop

theorem clip_norm (x : ℝ) : ‖clip x‖ ≤ 2 := by
  rw [Real.norm_eq_abs, clip]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clip_scalar (x : ℝ) :
    -(x * x) ≤ clip x - x ∧ clip x - x ≤ x * x ∧
    -((x - 1) * (x - 1)) ≤ clip x - x ∧ clip x - x ≤ (x - 1) * (x - 1) ∧
    clip x * clip x ≤ x * x ∧
    (clip x - 1) * (clip x - 1) ≤ (x - 1) * (x - 1) := by
  rcases le_or_gt x (-2) with h | h
  · rw [clip, min_eq_left (by linarith), max_eq_left h]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith
  rcases le_or_gt x 2 with h' | h'
  · rw [clip, min_eq_left h', max_eq_right h.le]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg (x - 1)]
  · rw [clip, min_eq_right h'.le, max_eq_right (by norm_num)]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The clipped estimator in (105). -/
def clipped (Z : Matrix α α ℂ) : Matrix α α ℂ := cfc clip Z

theorem clipped_hermitian (Z : Matrix α α ℂ) : (clipped Z)ᴴ = clipped Z :=
  (cfc_predicate clip Z : IsSelfAdjoint (cfc clip Z))

theorem clipped_norm (Z : Matrix α α ℂ) : ‖clipped Z‖ ≤ 2 :=
  norm_cfc_le zero_le_two fun x _ => clip_norm x

theorem clipped_order (Z : Matrix α α ℂ) (hZ : Zᴴ = Z) :
    -(Z * Z) ≤ clipped Z - Z ∧ clipped Z - Z ≤ Z * Z ∧
    -((Z - 1) * (Z - 1)) ≤ clipped Z - Z ∧ clipped Z - Z ≤ (Z - 1) * (Z - 1) ∧
    clipped Z * clipped Z ≤ Z * Z ∧
    (clipped Z - 1) * (clipped Z - 1) ≤ (Z - 1) * (Z - 1) := by
  have hz : IsSelfAdjoint Z := hZ
  have h₁ := cfc_mono (a := Z) (fun x (_ : x ∈ spectrum ℝ Z) => (clip_scalar x).1)
  have h₂ := cfc_mono (a := Z) (fun x (_ : x ∈ spectrum ℝ Z) => (clip_scalar x).2.1)
  have h₃ := cfc_mono (a := Z) (fun x (_ : x ∈ spectrum ℝ Z) => (clip_scalar x).2.2.1)
  have h₄ := cfc_mono (a := Z) (fun x (_ : x ∈ spectrum ℝ Z) => (clip_scalar x).2.2.2.1)
  have h₅ := cfc_mono (a := Z) (fun x (_ : x ∈ spectrum ℝ Z) => (clip_scalar x).2.2.2.2.1)
  have h₆ := cfc_mono (a := Z) (fun x (_ : x ∈ spectrum ℝ Z) => (clip_scalar x).2.2.2.2.2)
  have hm0 := cfc_mul (fun x : ℝ => x) (fun x => x) Z
  have hm1 := cfc_mul (fun x : ℝ => x - 1) (fun x => x - 1) Z
  have hm2 := cfc_mul clip clip Z
  have hm3 := cfc_mul (fun x => clip x - 1) (fun x => clip x - 1) Z
  have hs0 := cfc_sub clip (fun x => x) Z
  have hs1 := cfc_sub clip (fun _ => 1) Z
  have hs2 := cfc_sub (fun x : ℝ => x) (fun _ => 1) Z
  simp only [cfc_neg, hm0, hm1, hm2, hm3, hs0, hs1, hs2, cfc_const_one ℝ Z hz, cfc_id' ℝ Z hz]
    at h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

end

end QuantumSwitch.Accuracy.TwoSided
