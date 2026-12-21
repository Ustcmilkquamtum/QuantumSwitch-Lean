import Accuracy.Optimal.Precision.Types
import Accuracy.Lower.Frame.Cutoff
import QuantumSwitch.Gaussian.Isotropy

/-!
# Gaussian coordinates of the varying private metric

Each two-sided rotation preserves the standard complex Gaussian law,
as does any permutation of the four elementary indices. The same maps
act isometrically for the Euclidean perturbations in the smooth cutoff.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Gaussian MeasureTheory Metric

namespace Prior

abbrev Ix (k : ℕ) := Pair k × Pair k
abbrev Point (k : ℕ) := Ix k → ℂ

def vector (M : CMatrix (Pair k)) : Point k := fun j => M j.1 j.2

theorem cycle (A : CMatrix (Pair k)) :
    trace (A * Aᴴ) = (lengthSq (vector A) : ℂ) := by
  simp only [trace,diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,lengthSq,vector,
    Fintype.sum_prod_type,Complex.ofReal_sum,Complex.ofReal_pow,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

def axis (U V : Face k) (x : Point k) :=
  vector (U.val * Gaussian.array x * V.valᴴ)

theorem iso (U : Face k) : U.valᴴ * U.val = 1 := U.property.1
theorem un (U : Face k) : U.val * U.valᴴ = 1 := U.property.2

theorem axis_inverse (U V : Face k) (x : Point k) : axis (star U) (star V) (axis U V x) = x := by
  change vector (U.valᴴ * (U.val * Gaussian.array x * V.valᴴ) * V.valᴴᴴ) = x
  rw [Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,← Matrix.mul_assoc,iso,Matrix.one_mul,
    Matrix.mul_assoc,iso,Matrix.mul_one]
  rfl

def rotation (U V : Face k) : Point k ≃ₗ[ℝ] Point k where
  toFun := axis U V
  invFun := axis (star U) (star V)
  map_add' x y := by
    change vector (U.val * (Gaussian.array x + Gaussian.array y) * V.valᴴ) = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' a x := by
    change vector (U.val * (a • Gaussian.array x) * V.valᴴ) = _
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  left_inv := axis_inverse U V
  right_inv x := by simpa using axis_inverse (star U) (star V) x

theorem rotation_length (U V : Face k) (x : Point k) :
    lengthSq (rotation U V x) = lengthSq x := by
  apply Complex.ofReal_injective
  change (lengthSq (vector (U.val * Gaussian.array x * V.valᴴ)) : ℂ) =
    (lengthSq (vector (Gaussian.array x)) : ℂ)
  rw [← cycle,← cycle,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (U.val * _),
    iso V,Matrix.mul_one,Matrix.mul_assoc,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ U.valᴴ,iso U,Matrix.mul_one]

def view (U V : Face k) (p : Equiv.Perm (Ix k)) (x : Point k) : Point k :=
  rotation U V x ∘ p

theorem view_standard (U V : Face k) (p : Equiv.Perm (Ix k)) :
    MeasurePreserving (view U V p) (standard (Ix k)) (standard (Ix k)) :=
  (Gaussian.reindex p.symm).comp (Gaussian.preserve _ (rotation_length U V))

theorem view_length (U V : Face k) (p : Equiv.Perm (Ix k)) (x : Point k) :
    lengthSq (view U V p x) = lengthSq x := by
  rw [← rotation_length U V x]
  exact Equiv.sum_comp p (fun j => ‖rotation U V x j‖^2)

theorem view_distance (U V : Face k) (p : Equiv.Perm (Ix k)) (x y : Point k) :
    ‖Gaussian.array (view U V p x) - Gaussian.array (view U V p y)‖ ≤
      dist (euclid x) (euclid y) := by
  refine Bound.norm_le ((hs_bound _).mono ?_) dist_nonneg
  rw [show Gaussian.array (view U V p x) - Gaussian.array (view U V p y) =
        Gaussian.array (view U V p (x-y)) by simp only [view,map_sub]; rfl]
  rw [show hsWeight (Gaussian.array (view U V p (x-y))) =
    lengthSq (view U V p (x-y)) by
      rw [lengthSq,Fintype.sum_prod_type]; rfl,view_length,lengthSq_norm,dist_eq_norm]
  unfold euclid
  rw [← map_sub]
  rfl

end Prior

end QuantumSwitch.Accuracy.Optimal.Precision
