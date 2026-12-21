import Accuracy.Optimal.Precision.PhysicalSignal
import Accuracy.Optimal.Precision.PhysicalEntries

/-!
# Averaging over the public frames
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
open MeasureTheory

namespace Prior
variable [NeZero k] [NeZero K] {n : ℕ} (C : Circuit k K n)
    (O : Angles k K)

def data (w : World k K) := coefficients C O (World.frames w)

def mean := ∫ w, data C O w ∂World.law k K

def average (G : Geometry k) := ∫ w, rawSignal C O (World.frames w) G ∂World.law k K

theorem data_continuous : Continuous (data C O) := by
  apply continuous_pi
  intro d
  apply continuous_pi
  intro p
  apply continuous_pi
  intro r
  have h (c : Bit) (e : Trace C) (v : Pair k) :=
    World.cont_decode C (Geometry.flat k) O (0,0) 0 c 3 none e v
  exact (h 0 (d.2.1,d.1) p).star.mul (h 1 (d.2.2,d.1) r)

theorem data_integrable : Integrable (data C O) (World.law k K) :=
  (data_continuous C O).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mean_linear (L : Table C →ₗ[ℂ] ℂ) :
    L (mean C O) = ∫ w, L (data C O w) ∂World.law k K :=
  (L.toContinuousLinearMap.integral_comp_comm (data_integrable C O)).symm

theorem mean_signal (G : Geometry k) : detected C (metric G) (mean C O) = average C O G := by
  rw [mean_linear,average]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
    detected_coefficients C O (World.frames w) G)

theorem mean_error {ε R : ℝ} (h : Simulates C ε) (G : Geometry k) (hO : O 0 = 1)
    {P : CMatrix (Pair k)} (hb : 0 < R) (hp : Bound (R^2) P) :
    ‖measured C P (metric G) (mean C O) -
      contract P (((2 : ℂ)⁻¹ * ((k : ℂ)⁻¹)^2) • metric G)‖ ≤ R * (4*ε) := by
  let L := measured C P (metric G)
  let z := contract P (((2 : ℂ)⁻¹ * ((k : ℂ)⁻¹)^2) • metric G)
  have hi : Integrable (fun w => L (data C O w)) (World.law k K) :=
    L.toContinuousLinearMap.integrable_comp (data_integrable C O)
  have hz : (∫ _ : World k K, z ∂World.law k K) = z := by simp
  change ‖L (mean C O) - z‖ ≤ _
  rw [mean_linear,← hz,← integral_sub hi (integrable_const z)]
  apply probability_bound
  intro w
  change ‖measured C P (metric G) (coefficients C O (World.frames w)) - z‖ ≤ _
  rw [measured_coefficients]
  exact h.observed_error G O hO (World.frames w) hb hp

/-- The metric lower bound. It suffices to control a single insertion on
each admissible private metric, with Haar averaging already performed. -/
theorem lower {ε z R : ℝ} (h : Simulates C ε) (hO : O 0 = 1)
    (hk : Fintype.card (Index K) ≤ k) (hε : 0 ≤ ε) (hz : 0 < z) (hz' : z ≤ 1/2)
    (hu : ∀ G, Allowed O z G → ‖average C O G‖ ≤ R) :
    1/2 ≤ R + 16384 * ε / z := by
  obtain ⟨W⟩ := window O hk
  refine W.squeeze (smooth_response C z (mean C O)) hz hz' hε ?_ ?_
  · intro x G hm hG
    rw [signal_response C hz,← hm,mean_signal]
    exact hu G hG
  · intro x G hm _ P hp
    rw [← measured_response,ideal,← hm]
    have hk' : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
    exact mean_error C O h G hO (by positivity) hp

end Prior

end QuantumSwitch.Accuracy.Optimal.Precision
