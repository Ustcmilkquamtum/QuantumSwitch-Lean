import Accuracy.Optimal.Shared.Mean
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Change of covariance for circular complex Gaussians

An arbitrary invertible complex change of coordinates has real Jacobian
equal to the squared absolute value of its determinant. We record the
integrability statement together with the integral identity.
-/

open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {I V : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Matrix I I ℂ}

theorem complex_change_volume (ha : IsUnit A.det) (f : (I → ℂ) → V) :
    (Integrable f ↔ Integrable (fun x => f (A *ᵥ x))) ∧
    (∫ x, f x) = ‖A.det‖^2 • ∫ x, f (A *ᵥ x) := by
  let L := A.toLin'.restrictScalars ℝ
  have hd : LinearMap.det L = ‖A.det‖^2 := by
    rw [show L = A.toLin'.restrictScalars ℝ by rfl,LinearMap.det_restrictScalars,
      Algebra.norm_complex_apply,LinearMap.det_toLin',Complex.normSq_eq_norm_sq]
  have hp : 0 < ‖A.det‖^2 := pow_pos (norm_pos_iff.mpr ha.ne_zero) _
  have hn : LinearMap.det L ≠ 0 := hd.symm ▸ hp.ne'
  have he : MeasurableEmbedding L :=
    (L.equivOfDetNeZero hn).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hm : Measure.map L volume = ENNReal.ofReal (‖A.det‖^2)⁻¹ • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,hd,abs_of_pos (inv_pos.mpr hp)]
  constructor
  · change Integrable f ↔ Integrable (f ∘ L)
    rw [← he.integrable_map_iff,hm,integrable_smul_measure
      (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hp)) ENNReal.ofReal_ne_top]
  · change (∫ x, f x) = ‖A.det‖^2 • ∫ x, f (L x)
    rw [← he.integral_map,hm,integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.mpr hp).le,smul_inv_smul₀ hp.ne']

theorem gaussian_change (ha : IsUnit A.det) {p : (I → ℂ) → ℝ}
    (hp : ∀ x, p (A *ᵥ x) = lengthSq (A *ᵥ x) - lengthSq x)
    (f : (I → ℂ) → V) :
    (Integrable (fun x => Real.exp (p x) • f x) (standard I) ↔
      Integrable (fun x => f (A *ᵥ x)) (standard I)) ∧
    (∫ x, Real.exp (p x) • f x ∂standard I) =
        ‖A.det‖^2 • ∫ x, f (A *ᵥ x) ∂standard I := by
  have hd (x : I → ℂ) :
      density (A *ᵥ x) • (Real.exp (p (A *ᵥ x)) • f (A *ᵥ x)) =
        density x • f (A *ᵥ x) := by
    rw [smul_smul,hp,density,density,mul_assoc,← Real.exp_add]
    unfold lengthSq
    rw [sub_eq_add_neg,neg_add_cancel_left]
  have hh := complex_change_volume ha (fun x => density x • (Real.exp (p x) • f x))
  simp_rw [hd] at hh
  rw [gaussian_integrable_iff,gaussian_integrable_iff,standard_integral,standard_integral]
  exact hh

end QuantumSwitch.Accuracy.Optimal.Shared
