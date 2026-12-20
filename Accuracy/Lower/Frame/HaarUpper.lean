import Accuracy.Lower.Frame.Joint

/-!
# The Haar upper bound for the full mixed response

The frames are averaged with the product Haar measure. In each of the
two ordered terms we integrate first in the frame of the last logical
channel on the corresponding control.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT MeasureTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

theorem probability_bound {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℂ} {a : ℝ} (h : ∀ x, ‖f x‖ ≤ a) :
    ‖∫ x, f x ∂μ‖ ≤ a := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h)

private theorem combine_controls {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f g r : X × X → ℂ} {a : ℝ}
    (hf : Integrable f (μ.prod μ)) (hg : Integrable g (μ.prod μ))
    (hr : Integrable r (μ.prod μ))
    (h₀ : ∀ U, ‖∫ V, f (U,V) ∂μ‖ ≤ a) (h₁ : ∀ V, ‖∫ U, g (U,V) ∂μ‖ ≤ a)
    (he : ∀ p, ‖r p - g p‖ ≤ a) :
    ‖∫ p, f p + r p ∂μ.prod μ‖ ≤ 3 * a := by
  have hu : ‖∫ p, f p ∂μ.prod μ‖ ≤ a := by
    rw [integral_prod f hf]
    exact probability_bound μ h₀
  have hv : ‖∫ p, g p ∂μ.prod μ‖ ≤ a := by
    rw [integral_prod_symm g hg]
    exact probability_bound μ h₁
  have hw := probability_bound (μ.prod μ) (f := fun p => r p - g p) he
  rw [integral_sub hr hg] at hw
  rw [integral_add hf hr, ← sub_add_cancel (∫ p, r p ∂μ.prod μ) (∫ p, g p ∂μ.prod μ)]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add hu ((norm_add_le _ _).trans (add_le_add hw hv))).trans ?_
  exact le_of_eq (by ring)

variable {k n : ℕ} [NeZero k]

def frames (k : ℕ) [NeZero k] : Measure (Basis k × Basis k) :=
  unitaryHaarMeasure.prod unitaryHaarMeasure

instance : IsProbabilityMeasure (frames k) := by
  unfold frames
  infer_instance

theorem frames_integrable {f : Basis k × Basis k → ℂ} (hf : Continuous f) :
    Integrable f (frames k) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace Location

structure Accurate (C : Protocol k n) (A B : Location k n) (ε : ℝ) : Prop where
  first : AccurateFrame C B A 0 ε
  second : AccurateFrame C A B 1 ε
  both : Aligned C A B ε

variable {C : Protocol k n} {A B : Location k n} {ε : ℝ}
    {P D : CMatrix (Pair k)} {I : Finset (Pair k)}

def average (C : Protocol k n) (A B : Location k n) (I : Finset (Pair k))
    (P D : CMatrix (Pair k)) : ℂ :=
  ∫ p, mixed C (A.frame p.1) (B.frame p.2) I P D ∂frames k

set_option maxHeartbeats 600000 in
theorem mixed_upper (hk : k^2 ≤ n) (hAB : Disjoint A.slots B.slots)
    (hI : SymmetricMask I) (hp : Bound 1 P) (hd : Bound 1 D)
    (hzA : A.G.Z * P = 0) (hzB : B.G.Z * D = 0)
    (he : ∀ U V, Accurate C (A.frame U) (B.frame V) ε) :
    ‖average C A B I P D‖ ≤ 3072 * errorScale n k ε := by
  have hf := frames_integrable (continuous_reply_joint C B A continuous_snd continuous_fst 0 I D P)
  have hg := frames_integrable (continuous_reply_joint C A B continuous_fst continuous_snd 1 I P D)
  have hr := frames_integrable (continuous_forward C A B continuous_fst continuous_snd I P D)
  rw [show (3072 : ℝ) * errorScale n k ε = 3 * (1024 * errorScale n k ε) by ring]
  refine combine_controls unitaryHaarMeasure hf hg hr ?_ ?_ ?_
  · exact fun U => reply_average 0 hk (B := B) (A := A.frame U) hAB.symm
      hI hd hp hzB (fun V => (he U V).first)
  · exact fun V => reply_average 1 hk (B := A) (A := B.frame V) hAB
      hI hp hd hzA (fun U => (he U V).second)
  · exact fun p => compare_controls hk hAB hI hp hd (he p.1 p.2).both

end Location
end QuantumSwitch.Accuracy.Lower.Frame
