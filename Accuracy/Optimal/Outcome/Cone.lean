import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Lifting a closed bound from finite positive sums to Bochner integrals -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Outcome

open MeasureTheory

variable {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_of_sums (f : Ω → E) (hi : Integrable f μ)
    {S : Set E} (hc : IsClosed S)
    (hs : ∀ (J : Type) [Fintype J] (z : J → Ω) (w : J → ℝ),
       (∀ i, 0 ≤ w i) → ∑ i, w i • f (z i) ∈ S) :
    (∫ z, f z ∂μ) ∈ S := by
  have hzero : (0 : E) ∈ S := by
    simpa using hs Empty Empty.elim (fun _ => 0) (fun _ => le_rfl)
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    have hf : f = 0 := funext fun z => isEmptyElim z
    simpa [hf] using hzero
  | inr h =>
  let T := {v : E | ∃ z : Ω, ∃ t : ℝ, 0 ≤ t ∧ v = t • f z}
  have hset : convexHull ℝ T ⊆ S := by
    intro y hy
    obtain ⟨J,inst,w,u,hw,_,hu,he⟩ := mem_convexHull_iff_exists_fintype.mp hy
    change ∀ i, ∃ z : Ω, ∃ t : ℝ, 0 ≤ t ∧ u i = t • f z at hu
    choose z t ht hz using hu
    rw [← he]
    simp_rw [hz,smul_smul]
    exact hs J z (fun i => w i*t i) (fun i => mul_nonneg (hw i) (ht i))
  apply closure_minimal hset hc
  by_contra hn
  obtain ⟨g,r,hs',hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ T).closure isClosed_closure hn
  have hg (z : Ω) (t : ℝ) (ht : 0 ≤ t) : t*g (f z) < r := by
    have h' := hs' _ (subset_closure (subset_convexHull ℝ T ⟨z,t,ht,rfl⟩))
    simpa only [map_smul,smul_eq_mul] using h'
  obtain ⟨x⟩ := h
  have hr' : 0 < r := by simpa using hg x 0 le_rfl
  have hle (z : Ω) : g (f z) ≤ 0 := by
    by_contra! hp
    have hu := hg z (r/g (f z)) (by positivity)
    rw [div_mul_cancel₀ _ hp.ne'] at hu
    exact (lt_irrefl r) hu
  rw [← g.integral_comp_comm hi] at hr
  exact ((integral_nonpos hle).trans hr'.le).not_gt hr

end QuantumSwitch.Accuracy.Optimal.Outcome
