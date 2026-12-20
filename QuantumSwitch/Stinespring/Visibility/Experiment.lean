import QuantumSwitch.Stinespring.Programming.Conditional
import QuantumSwitch.Stinespring.Visibility.Interference
import QuantumSwitch.Stinespring.Visibility.Moment
import QuantumSwitch.Stinespring.Yoshida.Grouped

/-!
# Identical single-use marginals with different two-use visibility

The two experiments use either the same Haar random unit vector twice
or two independent ones. Even the entire mean single-call channels agree.
The joint circuit distinguishes the two experiments whenever |E| > 1.

Source: arXiv:2611.10615v5, Supplemental Material S4, opening example.
-/

namespace QuantumSwitch.Visibility

open QIT Matrix Wires MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {T E : Type} [Fintype T] [DecidableEq T] [Fintype E] [DecidableEq E] [Nonempty E]

theorem mean_append (a : E) (X : CMatrix T) :
    (∫ U, (append T (column a U)).map X ∂unitaryHaarMeasure) =
      Matrix.kronecker X (State.maximallyMixed E).matrix := by
  have hc : Continuous (fun U : UGroup E => (append T (column a U)).map X) := by
    apply continuous_matrix
    rintro ⟨x,i⟩ ⟨y,j⟩
    simp_rw [append_entry]
    exact continuous_const.mul ((column_continuous a).matrix_elem i j)
  have hi := hc.integrable_of_hasCompactSupport (μ := unitaryHaarMeasure)
    (HasCompactSupport.of_compactSpace _)
  ext ⟨x,i⟩ ⟨y,j⟩
  rw [Yoshida.entry_integral hi]
  simp_rw [append_entry]
  rw [integral_const_mul, first_moment]
  simp [Matrix.kronecker]

theorem mean_fixed (u : PureVector E) (b : E) :
    (∫ V, visibility u (column b V) ∂unitaryHaarMeasure) = (Fintype.card E : ℂ)⁻¹ := by
  have h (i k : E) : Continuous
      (fun V : UGroup E => u.state.matrix i k * (column b V).state.matrix k i) :=
    continuous_const.mul ((column_continuous b).matrix_elem k i)
  have hrow (i : E) :
      (∫ V, ∑ k, u.state.matrix i k * (column b V).state.matrix k i ∂unitaryHaarMeasure) =
        u.state.matrix i i * (Fintype.card E : ℂ)⁻¹ := by
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, first_moment]
      simp [Matrix.one_apply, mul_ite]
    · exact fun k _ => (h i k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [visibility_expand]
  rw [integral_finsetSum]
  · simp_rw [hrow]
    have hu : ∑ i, u.state.matrix i i = 1 := u.state.trace_eq_one
    rw [← Finset.sum_mul, hu, one_mul]
  · exact fun i _ => (continuous_finsetSum _ fun k _ => h i k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem mean_common (a : E) :
    (∫ U, visibility (column a U) (column a U) ∂unitaryHaarMeasure) = 1 := by
  simp [visibility_self]

theorem mean_independent (a b : E) :
    (∫ U, ∫ V, visibility (column a U) (column b V)
      ∂unitaryHaarMeasure ∂unitaryHaarMeasure) = (Fintype.card E : ℂ)⁻¹ := by
  simp [mean_fixed]

/-- The difference occurs on any input with nonzero coherence in a
selected control block, in particular for a plus-control input. -/
theorem distinguish (φ : PureVector T) (a b : E) (hd : 1 < Fintype.card E)
    (X : CMatrix (Fin 2 × T)) (x y : T) (hx : X (0,x) (1,y) ≠ 0) :
    (∫ U, partialTraceB ((joint φ (column a U) (column a U)).map X) (0,x) (1,y)
      ∂unitaryHaarMeasure) ≠
    (∫ U, ∫ V, partialTraceB ((joint φ (column a U) (column b V)).map X) (0,x) (1,y)
      ∂unitaryHaarMeasure ∂unitaryHaarMeasure) := by
  simp_rw [interference, integral_const_mul, mean_common, mean_independent]
  intro he
  have h := mul_left_cancel₀ hx he
  exact (Nat.ne_of_gt hd) (by exact_mod_cast (inv_eq_one.mp h.symm))

/-- The normalized plus vector on the control. -/
def plus : PureVector (Fin 2) where
  amp _ := DME.halfAmp
  trace_rankOne_eq_one := by
    change (∑ _ : Fin 2, DME.halfAmp * star DME.halfAmp) = 1
    simp [DME.halfAmp_square]

/-- The actual state in the example is detected for every target state.
At least one diagonal target entry is nonzero by normalization. -/
theorem distinguish_plus (φ : PureVector T) (a b : E) (hd : 1 < Fintype.card E)
    (ρ : State T) :
    ∃ x : T,
      (∫ U, partialTraceB
        ((joint φ (column a U) (column a U)).map (plus.state.prod ρ).matrix) (0,x) (1,x)
          ∂unitaryHaarMeasure) ≠
      (∫ U, ∫ V, partialTraceB
        ((joint φ (column a U) (column b V)).map (plus.state.prod ρ).matrix) (0,x) (1,x)
          ∂unitaryHaarMeasure ∂unitaryHaarMeasure) := by
  obtain ⟨x,hx⟩ : ∃ x, ρ.matrix x x ≠ 0 := by
    by_contra! h
    have hz : (∑ x, ρ.matrix x x) = 1 := ρ.trace_eq_one
    simp [h] at hz
  refine ⟨x, distinguish φ a b hd _ x x ?_⟩
  change DME.halfAmp * star DME.halfAmp * ρ.matrix x x ≠ 0
  rw [DME.star_halfAmp, DME.halfAmp_square]
  exact mul_ne_zero (by norm_num) hx

end

end QuantumSwitch.Visibility
