import Accuracy.Lower.Frame.IbpSum

/-!
# The averaged response in reverse order

The Haar identity leaves two inner products involving small components.
Their other factors are precisely the two ordered directional vectors,
in opposite colour directions. The resulting error is uniform in both
private metrics and in the other physical frame.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} {C : Protocol k n}

def errorScale (n k : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)^3 * ε) * ((k : ℝ)⁻¹)^2

theorem errorScale_nonneg (n k : ℕ) (ε : ℝ) : 0 ≤ errorScale n k ε := by
  unfold errorScale
  positivity

theorem direction_error {U : Type} [Fintype U] {ε : ℝ} {v w : U → ℂ}
    (hv : weight v ≤ ε)
    (hw : weight w ≤ 512^2 * (n : ℝ)^3 * ((k : ℝ)⁻¹)^4) :
    ‖overlap v w‖ ≤ 512 * errorScale n k ε := by
  have he := (weight_nonneg v).trans hv
  have h := (overlap_sq v w).trans (mul_le_mul hv hw (weight_nonneg _) he)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (errorScale_nonneg _ _ _))
  rw [errorScale, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact h.trans (le_of_eq (by ring))

namespace Location

variable {B A : Location k n} {c d : Bit} {I : Finset (Pair k)}
  {P D : CMatrix (Pair k)} {ε : ℝ}

def AccurateFrame (C : Protocol k n) (B A : Location k n) (b : Bit) (ε : ℝ) :=
  ∀ a : Bit, weight (residual C b B.V a (trajectory C (B.family A) b a)) ≤ ε

theorem reply_error [NeZero k] (b : Bit) (hk : k^2 ≤ n)
    (hBA : Disjoint B.slots A.slots) (hI : SymmetricMask I)
    (hp : Bound 1 P) (hd : Bound 1 D) (hz : B.G.Z * P = 0)
    (he : AccurateFrame C B A b ε) :
    ‖reply C B A b 0 1 I P D + defect C B A b 0 1 I P D‖ ≤ 1024 * errorScale n k ε := by
  let u := trajectory C (B.family A) b 0
  let v := trajectory C (B.family A) b 1
  let X := weighted C B A b 1 0 1 I P D
  let Y := weighted C B A b 0 1 0 I (turn P) (turn D)
  have hf : B.G.face 0 1 * P = 0 := by rw [B.G.face_forward, hz]
  have hr := turn_horizontal B.G hz
  have hx := weighted_bound C b 1 hk hBA (show (0 : Bit) ≠ 1 by decide) hp hd hf I
  have hy := weighted_bound C b 0 hk hBA (show (1 : Bit) ≠ 0 by decide)
    (turn_bound hp) (turn_bound hd) hr I
  have h0 : overlap u X = 0 := weighted_zero C b 1 0 hBA (by decide) hf I D
  have hu : ‖overlap (inFrame C b B.V 0 u) X‖ ≤ 512 * errorScale n k ε := by
    have hu' := direction_error (he 0) hx
    change ‖overlap (u - inFrame C b B.V 0 u) X‖ ≤ _ at hu'
    rwa [overlap_sub_left, h0, zero_sub, norm_neg] at hu'
  have hv : ‖overlap Y (inFrame C b B.V 0 v)‖ ≤ 512 * errorScale n k ε := by
    rw [residual_project b B.V (show (0 : Bit) ≠ 1 by decide) v,
      overlap_flip (inFrame C b B.V 0 _) Y, RCLike.norm_conj]
    exact direction_error ((inFrame_bound b B.V 0 _).trans (he 1)) hy
  rw [defect_eq C B A b 0 1 hI, add_comm, sub_add_cancel]
  exact (norm_sub_le _ _).trans ((add_le_add hu hv).trans (le_of_eq (by ring)))

theorem continuous_Q [NeZero k] (b c : Bit) (i j : Visible k) :
    Continuous (fun V : Basis k => Q b V c i j) := by
  unfold Q
  simp only [Matrix.of_apply]
  by_cases hj : j = slot j.2.2.2
  · simp only [ite_eq_left hj, physical, out, column]
    by_cases h₁ : i.1 = b <;> by_cases h₂ : i.2.1 = 2 <;> simp [h₁,h₂] <;> try exact continuous_const
    exact (Haar.HasD.entry (c,j.2.2.2) (c,j.2.2.2) i.2.2 (c,j.2.2.2)).continuous
  · simp only [ite_eq_right hj]
    exact continuous_const

theorem continuous_reduced [NeZero k] (C : Protocol k n) (B A : Location k n) (b c : Bit) :
    Continuous (fun V => reduced C (B.frame V) A b c) := by
  have hf := (trajectory_deriv C B A b c 0 1 (0,0)).continuous
  apply continuous_pi
  rintro ⟨r,h,a,y⟩
  change Continuous (fun V : Basis k => ∑ j : Visible k, conj (Q b V c j y) *
    trajectory C ((B.frame V).family A) b c (r,h,a,j))
  exact continuous_finsetSum _ fun j _ =>
    (continuous_Q b c j y).star.mul ((continuous_apply (r,h,a,j)).comp hf)

theorem continuous_reply [NeZero k] (C : Protocol k n) (B A : Location k n) (b c d : Bit)
    (I : Finset (Pair k)) (P D : CMatrix (Pair k)) :
    Continuous (fun V => reply C (B.frame V) A b c d I P D) :=
  continuous_overlap (continuous_reduced C B A b c)
    ((correlation C B A c d I false D P).continuous_of_finiteDimensional.comp
      (continuous_reduced C B A b d))

set_option maxHeartbeats 600000 in
theorem reply_average [NeZero k] (b : Bit) (hk : k^2 ≤ n)
    (hBA : Disjoint B.slots A.slots) (hI : SymmetricMask I)
    (hp : Bound 1 P) (hd : Bound 1 D) (hz : B.G.Z * P = 0)
    (he : ∀ V : Basis k, AccurateFrame C (B.frame V) A b ε) :
    ‖∫ V, reply C (B.frame V) A b 0 1 I P D ∂unitaryHaarMeasure‖ ≤
      1024 * errorScale n k ε := by
  have ht := defect_integral C B A b (show (0 : Bit) ≠ 1 by decide) I P D
  have hu := Haar.integrable (continuous_reply C B A b 0 1 I P D)
  rw [← add_zero (∫ V, reply C (B.frame V) A b 0 1 I P D ∂unitaryHaarMeasure),
    ← ht.2, ← integral_add hu ht.1]
  simpa using norm_integral_le_of_norm_le_const (μ := unitaryHaarMeasure)
    (f := fun V => reply C (B.frame V) A b 0 1 I P D + defect C (B.frame V) A b 0 1 I P D)
    (Filter.Eventually.of_forall fun V => reply_error b hk hBA hI hp hd hz (he V))

end Location
end QuantumSwitch.Accuracy.Lower.Frame
