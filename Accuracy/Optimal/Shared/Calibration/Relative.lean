import Accuracy.Optimal.Shared.Calibration.TwoSided
import Accuracy.Optimal.Shared.Calibration.Test

/-! # Two distinct rotations have small matrix coefficients -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Haar

variable {T : Type} [Fintype T] [DecidableEq T] {n m : ℕ} {a d : Fin n}

def relative (p : Orient T n) (a d : Fin n) : CMatrix T := (p a).val * (p d).valᴴ

@[fun_prop] theorem relative_continuous (a d : Fin n) :
    Continuous (fun p : Orient T n => relative p a d) := by unfold relative; fun_prop

theorem relative_left (p U : Orient T n) (a d : Fin n) :
    relative (U*p) a d = (U a).val * relative p a d * (U d).valᴴ := by
  change ((U a).val*(p a).val) * ((U d).val*(p d).val)ᴴ = _
  simp only [relative,conjTranspose_mul,Matrix.mul_assoc]

variable [Nonempty T]

theorem relative_norm (p : Orient T n) (a d : Fin n) : ‖relative p a d‖ ≤ 1 :=
  (op_contract_left (rotation_norm _) _).trans (adjoint_contract (rotation_norm _))

theorem relative_gap (p q : Orient T n) (a d : Fin n) :
    ‖relative p a d - relative q a d‖ ≤ 2 * gap p q := by
  have he : relative p a d - relative q a d =
      ((p a).val-(q a).val) * (p d).valᴴ + (q a).val * ((p d).val-(q d).val)ᴴ := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
    unfold relative
    abel
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (op_contract_right (adjoint_contract (rotation_norm (p d))) _).trans
      ((op_le_hs _).trans (gap_component _ _ _))
  refine (op_contract_left (rotation_norm _) _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (op_le_hs _).trans (gap_component _ _ _)

theorem left_average {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Orient T n) (f : Orient T n → E) :
    (∫ p, f (U*p) ∂draws T n) = ∫ p, f p ∂draws T n :=
  integral_mul_left_eq_self f U

theorem relative_zero (h : a ≠ d) (x y : Vec T) :
    (∫ p, test x y (relative p a d) ∂draws T n) = 0 := by
  let U := fun j : Fin n => if j = a then -(1 : Frame T) else 1
  have he (p : Orient T n) : test x y (relative (U*p) a d) = -test x y (relative p a d) := by
    rw [relative_left]
    simp [U,h.symm,show (-(1 : Frame T)).val = -(1 : CMatrix T) from rfl]
  have hi := left_average U (fun p => test x y (relative p a d))
  simp only [he,integral_neg] at hi
  exact neg_eq_self.mp hi

theorem relative_tail (h : a ≠ d) {x y : Vec T} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hs : 2 * (spread n * Real.sqrt (m / (Fintype.card T:ℝ))) ≤ r) :
    (draws T n).real {p | 4*r ≤ ‖test x y (relative p a d)‖} ≤
      4 * (Real.exp (-(m:ℝ)) * (2+r) / r) := by
  have hc : Continuous (fun p : Orient T n => test x y (relative p a d)) :=
    (test x y).continuous_of_finiteDimensional.comp (relative_continuous a d)
  have hb (p : Orient T n) : ‖test x y (relative p a d)‖ ≤ 1 :=
    (test_bound hx hy _).trans (relative_norm _ _ _)
  have hd := centered_norm MeasurableSet.univ hc zero_le_one hb hr hm (by
    intro p _ q _ hp
    rw [← map_sub] at hp
    exact le_of_mul_le_mul_left (hs.trans (hp.trans
      ((test_bound hx hy _).trans (relative_gap _ _ _ _)))) (by norm_num))
  simpa [relative_zero h] using hd

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
