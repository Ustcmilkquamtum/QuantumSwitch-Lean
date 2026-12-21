import Accuracy.Optimal.Moments.Testing

/-! # Initial exponential bounds for the full physical prefix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

theorem mean_weight_le {T : Type} [Fintype T] (f : Basis k → T → ℂ) {B : ℝ}
    (h : ∀ V, weight (f V) ≤ B) :
    (∫ V, weight (f V) ∂unitaryHaarMeasure) ≤ B := by
  simpa using (integral_mono_of_nonneg
    (μ := (unitaryHaarMeasure : Measure (Basis k))) (f := fun V => weight (f V))
    (Filter.Eventually.of_forall fun V => weight_nonneg _) (integrable_const B)
    (Filter.Eventually.of_forall h))

theorem coeff_change (a : L.Rows (Data k)) (M : Matrix (L.Space (Data k)) (Tape k n × X) ℂ)
    (g : CMatrix (Data k)) :
    weight (liftOp X (L.action g ⊗ₖ (1 : CMatrix (Tape k n))) *ᵥ coeff a M) =
      ∫ V : Basis k, weight (Layers.sample a M (V.val*g)) ∂unitaryHaarMeasure := by
  rw [← Tracks.frame _ _ (Layers.embed_action a _),coeff]
  have he : ∀ v : L.Space (Data k) × Tape k n × X → ℂ,
      weight (v ∘ shuffle k n X L) = weight v := fun _ => weight_reindex _ _
  rw [he,Layers.pack_left _ _ _ (Layers.embed_action a _)]
  exact Layers.pack_change a M g

theorem small_mag {T : Type} [Fintype T] {v : T → ℂ} {b : ℝ}
    (hb : 0 ≤ b) (h : weight v ≤ Real.exp b) : mag v ≤ Real.exp b :=
  mag_le _ (Real.exp_pos _).le (h.trans (le_self_pow₀ (Real.one_le_exp_iff.mpr hb) (by decide)))

namespace Chain.DataBounds

variable {P : Chain k q} {D : P.Split} (h : DataBounds D A r)
include h

theorem front_all (t : Fin (q+1)) :
    ∃ (L : Layers) (a : L.Rows (Data k)) (v : Packed L k t.val (P.X t)),
      Tracks a (P.fieldAt t) v ∧ ∀ u, Ready (mix u L t.val)
        (width A (load q k)) (exponent A) v := by
  obtain ⟨L,a,M,hf,hM⟩ := D.realize_state t
  have ht : Tracks a (P.fieldAt t) (coeff a M) := ⟨M,funext hf,rfl⟩
  have hp := exponent_nn h.large
  have hb : 0 ≤ exponent A*k := by positivity
  refine ⟨L,a,_,ht,fun u => ⟨?_,?_⟩⟩
  · apply mag_le _ zero_le_one
    rw [← ht.size,one_pow]
    exact mean_weight_le _ (fun V => (D.weight_eq V t).le.trans h.normalized)
  intro G hG
  apply small_mag hb
  rw [lift_adj]
  rcases hG with ⟨g,hg,rfl⟩|⟨g,hg,rfl⟩
  · rw [WordAct.adj]
    have hs := ht.records ((u.rep t.val).act gᴴ)
    change weight (liftOp (P.X t) ((1 : CMatrix (L.Space (Data k))) ⊗ₖ
      (u.rep t.val).act gᴴ) *ᵥ coeff a M) ≤ _
    rw [← hs.size]
    exact mean_weight_le _ (fun V => h.tilt_count u V t hg.1.dagger)
  rw [WordAct.adj,Matrix.conjTranspose_nonsing_inv,(hg.pd h.width_bound).isHermitian.eq]
  change weight (liftOp (P.X t) (L.action g⁻¹ ⊗ₖ (1 : CMatrix (Tape k t.val))) *ᵥ coeff a M) ≤ _
  rw [coeff_change]
  exact mean_weight_le _ fun V => by rw [← hM]; exact h.tilt_frame V t hg

theorem front (u : Axes k) (t : Fin (q+1)) :
    ∃ (L : Layers) (a : L.Rows (Data k)) (v : Packed L k t.val (P.X t)),
      Tracks a (P.fieldAt t) v ∧ Ready (mix u L t.val)
        (width A (load q k)) (exponent A) v := by
  obtain ⟨L,a,v,ht,hr⟩ := h.front_all t
  exact ⟨L,a,v,ht,hr u⟩

theorem weighted (u : Axes k) (t : Fin (q+1)) {s : ℝ} (hs : s ≤ 0) :
    ∃ (L : Layers) (a : L.Rows (Data k)) (v : Packed L k t.val (P.X t)),
      Tracks a (P.atCut u s t) v ∧ Ready (mix u L t.val)
        (width A (load q k)) (exponent A) v := by
  obtain ⟨L,a,v,hv,h₀⟩ := h.front u t
  exact ⟨L,a,_,hv.records _,h₀.shade hs⟩

end Chain.DataBounds

end QuantumSwitch.Accuracy.Optimal.Moments
