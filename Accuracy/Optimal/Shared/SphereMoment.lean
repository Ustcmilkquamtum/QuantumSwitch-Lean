import Accuracy.Optimal.Shared.Angular
import Accuracy.Optimal.Shared.Masked
import Accuracy.Optimal.Shared.Radial

/-! # Exact coherent powers under invariant sphere measure -/

open Matrix QIT MeasureTheory
open scoped MatrixOrder ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Haar Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

omit [Fintype T] [DecidableEq T] in
theorem ray_scale (c : ℝ) (x : T → ℂ) : ray (c • x) = c^2 • ray x := by
  ext i j
  simp [ray,vecMulVec,Complex.real_smul]
  ring

omit [Fintype T] in
theorem masked_scale (s : Finset (Fin n)) (c : ℝ) (A : CMatrix T) :
    masked s (c • A) = c^s.card • masked s A := by
  ext u v
  rw [masked_entry,Matrix.smul_apply,masked_entry]
  simp only [Matrix.smul_apply,Complex.real_smul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_coe,Complex.ofReal_pow,mul_assoc]

theorem masked_polar (i : T) (s : Finset (Fin n)) (U : Frame T) (x : T → ℂ) :
    masked s (ray (vectorPolar i (U,x))) =
      lengthSq x ^ s.card • masked s (ray (direction i U)) := by
  rw [vectorPolar,ray_scale,Real.sq_sqrt (lengthSq_nonneg x),masked_scale]

variable [Nonempty T]

theorem direction_integral (i : T) (s : Finset (Fin n)) (u v : Words n T) :
    (∫ x, masked s (ray x) u v ∂standard T) =
      ((Fintype.card T).ascFactorial s.card : ℝ) •
        ∫ U, masked s (ray (direction i U)) u v ∂unitaryHaarMeasure := by
  have hi := masked_ray_int s u v
  have hm := vectorPolar_preserving i
  have hp : Integrable (fun z => masked s (ray (vectorPolar i z)) u v)
      ((unitaryHaarMeasure (a := T)).prod (standard T)) := hm.integrable_comp_of_integrable hi
  rw [← pull_integral hm hi.aestronglyMeasurable,integral_prod _ hp]
  simp only [masked_polar,Matrix.smul_apply,integral_smul_const,radial_moment]
  rw [integral_smul]

def symDimension (k r : ℕ) : ℝ := (k+r-1).choose r

theorem symDimension_pos {k : ℕ} (hk : 0 < k) (r : ℕ) : 0 < symDimension k r := by
  unfold symDimension
  exact_mod_cast Nat.choose_pos (by omega)

theorem masked_direction_mean (i : T) (s : Finset (Fin n)) :
    symDimension (Fintype.card T) s.card •
      meanMat unitaryHaarMeasure (fun U => masked s (ray (direction i U))) =
      subsetSym (wires T n) s := by
  ext u v
  have hh := congrArg (fun M => M u v) (masked_ray_gaussian (T := T) s)
  change (∫ x, masked s (ray x) u v ∂standard T) =
    (s.card.factorial : ℂ) * (subsetSym (wires T n) s u v) at hh
  rw [direction_integral i,Nat.ascFactorial_eq_factorial_mul_choose',Nat.cast_mul,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc] at hh
  rw [Matrix.smul_apply,meanMat_apply,Complex.real_smul]
  exact mul_left_cancel₀ (show (s.card.factorial : ℂ) ≠ 0 by positivity) hh

theorem masked_direction_int (i : T) (s : Finset (Fin n)) :
    intMat unitaryHaarMeasure (fun U => masked s (ray (direction i U))) := by
  intro u v
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  simp only [masked_ray_entry]
  fun_prop

end QuantumSwitch.Accuracy.Optimal.Shared
