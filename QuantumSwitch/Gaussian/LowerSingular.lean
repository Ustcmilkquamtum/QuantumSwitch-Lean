import QuantumSwitch.Gaussian.Polar
import QuantumSwitch.Gaussian.Tails

/-! # A bounded inverse for the positive factor outside an exceptional set -/

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

theorem pull_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν]
    {f : X → Y} (hf : MeasurePreserving f μ ν) (s : Set Y) :
    μ.real {x | f x ∈ s} ≤ ν.real s := by
  refine (measureReal_mono (Set.preimage_mono (f := f) (subset_toMeasurable ν s))
    (by rw [hf.measure_preimage (measurableSet_toMeasurable ν s).nullMeasurableSet]
        exact measure_ne_top _ _)).trans_eq ?_
  exact (pull hf (measurableSet_toMeasurable ν s)).trans (by simp [Measure.real])

variable {E K : Type} [Fintype E] [Fintype K] [DecidableEq K]

def RegularRadius (x : E × K → ℂ) : Prop :=
  ∃ L : Matrix K K ℂ, radiusMat x * L = 1 ∧ ‖L‖^2 ≤ 4 / Fintype.card E

theorem radius_mv (x : E × K → ℂ) (v : K → ℂ) :
    lengthSq (radiusMat x *ᵥ v) = lengthSq (array x *ᵥ v) := by
  apply Complex.ofReal_injective
  rw [lengthSq_inner,lengthSq_inner,star_mulVec,star_mulVec,dotProduct_mulVec,
    dotProduct_mulVec,vecMul_vecMul,vecMul_vecMul,radiusMat_star,radiusMat_sq]

theorem regular_of_lower [Nonempty E] (x : E × K → ℂ)
    (h : ∀ v, (Fintype.card E:ℝ)/4 * lengthSq v ≤ lengthSq (array x *ᵥ v)) :
    RegularRadius x := by
  have he : 0 < (Fintype.card E:ℝ) := by positivity
  have h₀ (v : K → ℂ) (hv : radiusMat x *ᵥ v = 0) : v = 0 := by
    have hh := h v
    rw [← radius_mv,hv,lengthSq_zero] at hh
    exact (lengthSq_eq_zero v).mp (le_antisymm
      (nonpos_of_mul_nonpos_right hh (by positivity)) (lengthSq_nonneg _))
  have hu : IsUnit (radiusMat x) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro a b hab
    apply sub_eq_zero.mp
    exact h₀ _ (by rw [Matrix.mulVec_sub,hab,sub_self])
  have hm := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  refine ⟨_,hm,matrix_le _ (by positivity) fun v hv => ?_⟩
  have hh := h ((radiusMat x)⁻¹ *ᵥ v)
  rw [← radius_mv,Matrix.mulVec_mulVec,hm,Matrix.one_mulVec,hv] at hh
  rw [le_div_iff₀ he]
  linarith

def radiusTail (D k : ℕ) : ℝ := 33^(2*k) * (2 * Real.exp (-(D:ℝ)/50))

theorem radius_tail (E K : Type) [Fintype E] [Fintype K] [DecidableEq K] [Nonempty E] :
    (standard (E × K)).real {x | ¬ RegularRadius x} ≤
      radiusTail (Fintype.card E) (Fintype.card K) := by
  refine le_trans ?_ ((pull_le (adjoint_preserving E K) _).trans (adjoint_tail K E))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx h
  exact hx (regular_of_lower x (fun v => by
    simpa only [array_entries,conjTranspose_conjTranspose] using (h v).1))

end QuantumSwitch.Gaussian
