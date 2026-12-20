import Accuracy.Score.Wirtinger.Field
import Accuracy.Score.Wirtinger.Branch
import Accuracy.Score.Ensemble

/-!
# Exact integration by parts for the homogeneous branches

The Gaussian draw is x, multiplied by the cutoff g. We then sample U
independently from Haar measure and use K = Uᵀ √C. The score S on this
probability space acts on the actual unaveraged physical response.
-/

open Matrix QIT QuantumSwitch.Gaussian MeasureTheory Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {p : ℝ} {x : Raw I} {m q : ℕ} (u : Cutoff I)

def seed (p : ℝ) (x : Raw I) := CFC.sqrt (success p x)

omit [Nonempty I] in
theorem seed_gram (hp : 0 < p) (hq : p ≤ 1/4) (hx : ‖scaled x‖ ≤ 1/2) :
    gram (seed p x) = success p x := by
  rw [gram, seed, sqrt_adjoint, CFC.sqrt_mul_sqrt_self _
    (success_posDef hp.le hq hx).posSemidef.nonneg]

omit [Nonempty I] in
theorem seed_unit (hp : 0 < p) (hq : p ≤ 1/4) (hx : ‖scaled x‖ ≤ 1/2) :
    IsUnit (seed p x) := by
  apply gram_unit
  rw [seed_gram hp hq hx]
  exact (success_posDef hp.le hq hx).isUnit

def point (p : ℝ) (x : Raw I) (U : Orbit I) := U.valᵀ * seed p x

theorem point_test (hp : 0 < p) (hq : p ≤ 1/4) (hx : x ∈ tsupport u.g) (U : Orbit I) :
    Test p (point p x U) (CFC.sqrt (erasure p x)) := test_sqrt hp hq (scaled_le u x hx) U

theorem point_unit (hp : 0 < p) (hq : p ≤ 1/4) (hx : x ∈ tsupport u.g) (U : Orbit I) :
    IsUnit (point p x U) := act_unit (seed_unit hp hq (scaled_le u x hx)) U

theorem parts {G : CMatrix I → CMatrix I} (hp : 0 < p) (hq : p ≤ 1/4)
    (hs : Smooth (G ∘ success p)) (hG : ContDiff ℝ 1 G) :
    MeanIdentity (standard (I × I))
      (fun x => u.g x * J (G ∘ gram) (seed p x))
      (fun x => u.g x * (S u p x * G (success p x)).trace) := by
  let R := fun x => center (G (success p x))
  have hr : Smooth R := by
    have hz : ‖scaled (0 : Raw I)‖ ≤ 1/2 := by
      rw [scaled, show array (0 : Raw I) = (0 : CMatrix I) from rfl, smul_zero, norm_zero]
      norm_num
    have h := response_jet (hG.differentiable (by simp) _)
      hs (seed_gram hp hq hz)
      (seed_unit hp hq hz)
    exact h.center.smooth
  have hh := score_identity u hr
  have h₁ : (fun x => u.g x * J (G ∘ gram) (seed p x)) =
      fun x => factor I p * (u.g x * divergence R x) := by
    funext x
    by_cases hx : x ∈ tsupport u.g
    · have hx' := scaled_le u x hx
      have hd := divergence_relation (hG.differentiable (by simp) _) hs (seed_gram hp hq hx')
        (seed_unit hp hq hx')
      change _ = factor I p * (u.g x * divergence (fun y => center (G (success p y))) x)
      rw [hd, mul_left_comm, ← mul_assoc (factor I p), factor_cancel I hp, one_mul]
    have hz : u.g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    rw [hz, zero_mul, zero_mul, mul_zero]
  have h₂ : (fun x => u.g x * (S u p x * G (success p x)).trace) =
      fun x => factor I p * (R x * u.densityScore x).trace := by
    funext x
    change u.g x • (S u p x * G (success p x)).trace = _
    rw [← Matrix.trace_smul, ← Matrix.smul_mul, S_weighted, weighted, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_mul_comm, ← center_dual]
    rfl
  rw [h₁,h₂]
  exact ⟨hh.left.const_mul _, hh.right.const_mul _, by
    rw [integral_const_mul, integral_const_mul, hh.eq]⟩

theorem branch_parts (H : Branch I m q) (hp : 0 < p) (hq : p ≤ 1/4) :
    MeanIdentity (standard (I × I))
      (fun x => u.g x * ∫ U, J (raw H) (point p x U) ∂unitaryHaarMeasure)
      (fun x => u.g x * (S u p x * meanResponse H p x).trace) := by
  have h₁ : (fun x => u.g x * ∫ U, J (raw H) (point p x U) ∂unitaryHaarMeasure) =
      fun x => u.g x * J (F H ∘ gram) (seed p x) := by
    funext x
    by_cases hx : x ∈ tsupport u.g
    · rw [raw_J H (seed_unit hp hq (scaled_le u x hx))]
      rfl
    have hz : u.g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    rw [hz, zero_mul, zero_mul]
  rw [h₁, ← F_slice]
  exact parts u hp hq (uncentered_smooth H p) (F_smooth H)

end QuantumSwitch.Accuracy.Score.Wirtinger
