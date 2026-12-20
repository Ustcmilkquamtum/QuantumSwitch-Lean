import QuantumSwitch.Gaussian.LowerSingular

/-! # Transfer of Gaussian exceptional sets to Haar frames -/

open QIT Matrix MeasureTheory QuantumSwitch.Haar
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Gaussian

variable {E K : Type} [Fintype E] [Fintype K] [DecidableEq E] [DecidableEq K]
  [Nonempty E] (ι : K ↪ E)

theorem transfer (S : Set (Frame E)) (hs : MeasurableSet S) (T : Set (E × K → ℂ))
    (h : ∀ (U : Frame E) (x : E × K → ℂ), x ∉ T →
      ∀ L : Matrix K K ℂ, cols ι U = array x * L → ‖L‖^2 ≤ 4/Fintype.card E → U ∉ S) :
    (unitaryHaarMeasure (a := E)).real S ≤
      (standard (E × K)).real T + radiusTail (Fintype.card E) (Fintype.card K) := by
  let μ := unitaryHaarMeasure (a := E)
  let ν := standard (E × K)
  have h₁ : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have h₃ := (pull_le h₂ _).trans (radius_tail E K)
  refine (pull h₁ hs).symm.le.trans ((measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (pull_le (polar_preserving ι) T) h₃)))
  rintro ⟨U,x⟩ hu
  by_cases hT : polar ι (U,x) ∈ T
  · exact Or.inl hT
  right
  rintro ⟨L,hl,hn⟩
  refine h U _ hT L ?_ hn hu
  rw [polar,array_entries,Matrix.mul_assoc,hl,Matrix.mul_one]

end QuantumSwitch.Gaussian
