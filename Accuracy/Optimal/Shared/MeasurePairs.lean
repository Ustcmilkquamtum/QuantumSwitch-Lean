import Accuracy.Optimal.Shared.HilbertRows

/-! # Matrix-valued samples of the collective measurement -/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Layers
open Gaussian Shared

variable (L : Layers) {T X : Type} [Fintype T] [DecidableEq T] [Fintype X]

def measuredMass (M : Matrix (L.Space T) X ℂ) (x : T × T → ℂ) : ℝ :=
  hsMass (L.measureIso x * M)

theorem measuredMass_nonneg (M : Matrix (L.Space T) X ℂ) (x : T × T → ℂ) :
    0 ≤ L.measuredMass M x := hsMass_nonneg _

theorem measuredMass_eq (M : Matrix (L.Space T) X ℂ) (x : T × T → ℂ) :
    (Mᴴ * L.measureEffect x * M).trace.re = L.measuredMass M x := by
  simp only [measuredMass,hsMass,measureEffect,conjTranspose_mul,Matrix.mul_assoc]

theorem measuredMass_mean (M : Matrix (L.Space T) X ℂ) :
    Integrable (L.measuredMass M) (standard (T × T)) ∧
      (∫ x, L.measuredMass M x ∂standard (T × T)) = hsMass M := by
  have h := L.measureEffect_int.trace_pair M M
  simp only [measuredMass_eq,measure_isometry,Matrix.mul_one] at h
  exact h

theorem action_invRoot {D : CMatrix T} (hd : D.PosDef) :
    (L.action (invRoot D))ᴴ * L.action (invRoot D) = L.action D⁻¹ := by
  rw [action_adjoint,invRoot_adjoint,action_mul,invRoot,CFC.sqrt_mul_sqrt_self _ hd.inv.posSemidef.nonneg]

theorem measuredMass_tilt {D : CMatrix T} (hd : D.PosDef) (M : Matrix (L.Space T) X ℂ) :
    Integrable (fun x => Real.exp (tiltScore D x) * L.measuredMass M x) (standard (T × T)) ∧
    (∫ x, Real.exp (tiltScore D x) * L.measuredMass M x ∂standard (T × T)) =
      (‖D.det‖⁻¹)^Fintype.card T * hsMass (L.action (invRoot D) * M) := by
  have h := (L.measureTilt_int hd).trace_pair M M
  have he : (Mᴴ * L.action D⁻¹ * M).trace.re = hsMass (L.action (invRoot D) * M) := by
    rw [← action_invRoot L hd,hsMass,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simpa only [measureLaplace _ hd,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul,measuredMass_eq,he] using h

theorem measuredMass_cross (M N : Matrix (L.Space T) X ℂ) {i j : T} (hij : i ≠ j) :
    let f (x : T × T → ℂ) :=
      ((L.measureIso x * N)ᴴ * (collectiveK x j i • (L.measureIso x * M))).trace.re
    Integrable f (standard (T × T)) ∧
      (∫ x, f x ∂standard (T × T)) = (Nᴴ * (L.gen (Matrix.single i j 1) * M)).trace.re := by
  have h := (L.measureFirst_int i j).trace_pair N M
  rw [L.measureFirst i j] at h
  simpa only [delta,ite_eq_right hij.symm,mul_zero,zero_smul,zero_add,
    measureEffect,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul] using h

end QuantumSwitch.Accuracy.Optimal.Moments.Layers
