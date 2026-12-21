import Accuracy.Optimal.Shared.Calibration.Robust

/-! # Uniform and local bounds for regularized frame inverses -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {T : Type} [Fintype T] [DecidableEq T] {A D : CMatrix T}

theorem inverse_diff (ha : IsUnit A) (hd : IsUnit D) :
    A⁻¹ - D⁻¹ = A⁻¹ * (D-A) * D⁻¹ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc A⁻¹ D D⁻¹,Matrix.mul_nonsing_inv D
    ((Matrix.isUnit_iff_isUnit_det _).mp hd),Matrix.mul_one,Matrix.nonsing_inv_mul A
      ((Matrix.isUnit_iff_isUnit_det _).mp ha),Matrix.one_mul]

theorem inverse_bound [Nonempty T] {s r : ℝ} (hs : 0 ≤ s) (hr : r < 1+s)
    (h : ‖1-A‖ ≤ r) (hi : IsUnit (A + s • 1)) : ‖(A + s • 1)⁻¹‖ ≤ (1+s-r)⁻¹ := by
  let Y := (A + s • 1)⁻¹
  have he : (1+s) • Y = (1 : CMatrix T) + (1-A)*Y := by
    have hz : (A + s • 1)*Y = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hi)
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul] at hz
    rw [Matrix.sub_mul,Matrix.one_mul,add_smul,one_smul,← hz]
    abel
  have h₁ := congrArg norm he
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h₁
  have h₂ := (norm_add_le (1 : CMatrix T) ((1-A)*Y)).trans
    (add_le_add le_rfl ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg Y))))
  rw [norm_one,← h₁] at h₂
  rw [← one_div (1+s-r),le_div_iff₀ (by linarith)]
  change ‖Y‖ * (1+s-r) ≤ 1
  nlinarith

theorem inverse_continuous {X : Type} [TopologicalSpace X] {f : X → CMatrix T}
    (hf : Continuous f) (h : ∀ x, IsUnit (f x)) : Continuous (fun x => (f x)⁻¹) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine (continuousAt_matrix_inv (f x) ?_).comp hf.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (h x)).ne_zero

variable {k n : ℕ} [NeZero k] [NeZero n] {c : ℝ} {P : Cuts k n} {p : Orient (Pair k) n}

def regular (p : Orient (Pair k) n) (P : Cuts k n) :=
  frame p (mask P) + (k:ℝ)⁻¹ • 1

def resolvent (p : Orient (Pair k) n) (P : Cuts k n) := (regular p P)⁻¹

omit [NeZero n] in
theorem regular_unit (p : Orient (Pair k) n) (hP : Admissible c P) :
    IsUnit (regular p P) := by
  rw [regular,add_comm]
  exact (((Matrix.PosDef.one (n:=Pair k) (R:=ℂ)).smul
    (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k)) : 0 < (k:ℝ)⁻¹)).add_posSemidef (frame_nonnegative p hP).posSemidef).isUnit

omit [NeZero n] in
theorem resolvent_continuous (hP : Admissible c P) :
    Continuous (fun p => resolvent p P) :=
  inverse_continuous (by unfold regular frame avg back; fun_prop) fun p => regular_unit p hP

theorem resolvent_norm (p : Orient (Pair k) n) (hP : Admissible c P) :
    ‖resolvent p P‖ ≤ k := by
  have hk : 0 < (k:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  exact (inverse_bound hk.le (by linarith) (frame_compl p hP)
    (regular_unit p hP)).trans_eq (by rw [add_sub_cancel_left,inv_inv])

omit [NeZero n] in
theorem resolvent_small (h : Robust c p) (hP : Admissible c P) :
    ‖resolvent p P‖ ≤ 2 := by
  have hk : 0 < (k:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k))
  refine (inverse_bound hk.le (by linarith) (h P hP) (regular_unit p hP)).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

omit [NeZero k] [NeZero n] in
theorem frame_unit (h : Robust c p) (hP : Admissible c P) : IsUnit (frame p (mask P)) := by
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one
    ((h P hP).trans_lt (by norm_num : (1:ℝ)/4 < 1))

omit [NeZero n] in
theorem frame_inverse (h : Robust c p) (hP : Admissible c P) :
    ‖(frame p (mask P))⁻¹‖ ≤ 2 := by
  have h₀ := inverse_bound (s:=0) le_rfl (by norm_num) (h P hP)
    (by simpa using frame_unit h hP)
  norm_num at h₀
  exact h₀.trans (by norm_num)

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
