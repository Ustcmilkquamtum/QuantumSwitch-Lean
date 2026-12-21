import Accuracy.Optimal.Shared.Calibration.Cuts

/-! # Averaging transported projections and distances -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Haar

variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}

def avg (A : Fin n → CMatrix T) : CMatrix T := (n:ℝ)⁻¹ • ∑ i, A i

omit [Fintype T] [DecidableEq T] in
theorem avg_sub (A B : Fin n → CMatrix T) :
    avg (fun i => A i - B i) = avg A - avg B := by
  rw [avg,Finset.sum_sub_distrib,smul_sub]
  rfl

omit [Fintype T] [DecidableEq T] in
theorem avg_const [NeZero n] (A : CMatrix T) : avg (fun _ : Fin n => A) = A := by
  rw [avg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0)]

omit [DecidableEq T] in
theorem avg_mul (A : Fin n → CMatrix T) (B : CMatrix T) :
    avg A * B = avg (fun i => A i * B) := by
  rw [avg,Matrix.smul_mul,Finset.sum_mul]
  rfl

theorem avg_le [NeZero n] (g : Fin n → ℝ) {r : ℝ} (h : ∀ i, g i ≤ r) :
    (n:ℝ)⁻¹ * ∑ i, g i ≤ r := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ)
    fun i _ => h i) (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq ?_
  simp [NeZero.ne n]

theorem avg_norm [NeZero n] (A : Fin n → CMatrix T) {r : ℝ} (h : ∀ i, ‖A i‖ ≤ r) :
    ‖avg A‖ ≤ r := by
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans (avg_le _ h)

omit [DecidableEq T] in
theorem avg_hs [NeZero n] (A : Fin n → CMatrix T) {r : ℝ} (h : ∀ i, hs (A i) ≤ r) :
    hs (avg A) ≤ r := by
  rw [avg,hs_smul,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hs_sum _ _) (by positivity)).trans (avg_le _ h)

def back (U : Frame T) (A : CMatrix T) := U.valᴴ * A * U.val

theorem back_mul (U V : Frame T) (A B : CMatrix T) :
    back U A * back V B = U.valᴴ * (A*(U.val*V.valᴴ)*B) * V.val := by
  simp only [back,Matrix.mul_assoc]

theorem back_sub (U : Frame T) (A B : CMatrix T) :
    back U (A-B) = back U A - back U B := by
  rw [back,Matrix.mul_sub,Matrix.sub_mul]
  rfl

theorem back_one (U : Frame T) : back U 1 = 1 := by
  rw [back,Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff'.mp U.property

theorem back_projection (U : Frame T) {A : CMatrix T} (h : IsStarProjection A) :
    IsStarProjection (back U A) := by
  constructor
  · change back U A * back U A = _
    rw [back_mul,show U.val * U.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.property,
      Matrix.mul_one,h.isIdempotentElem.eq]
    rfl
  change (back U A)ᴴ = _
  simp only [back,conjTranspose_mul,conjTranspose_conjTranspose,
    show Aᴴ = A from h.isSelfAdjoint,Matrix.mul_assoc]

variable [Nonempty T]

theorem back_norm (U : Frame T) (A : CMatrix T) : ‖back U A‖ ≤ ‖A‖ :=
  (op_contract_right (rotation_norm U) _).trans
    (op_contract_left (adjoint_contract (rotation_norm U)) _)

theorem back_gap (U V : Frame T) (A : CMatrix T) :
    hs (back U A - back V A) ≤ 2 * ‖A‖ * hs (U.val-V.val) := by
  have he : back U A - back V A =
      (U.val-V.val)ᴴ * A * U.val + V.valᴴ * A * (U.val-V.val) := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub]
    unfold back
    abel
  rw [he,mul_assoc (2:ℝ),two_mul]
  refine (hs_triangle _ _).trans (add_le_add ?_ ?_)
  · refine (hs_mul_right _ _).trans ((mul_le_of_le_one_right (hs_nonneg _)
      (rotation_norm U)).trans ((hs_mul_right _ _).trans_eq ?_))
    rw [hs_adjoint,mul_comm]
  exact (hs_mul_left _ _).trans (mul_le_mul_of_nonneg_right
    (op_contract_left (adjoint_contract (rotation_norm V)) _) (hs_nonneg _))

def frame (p : Orient T n) (A : Fin n → CMatrix T) := avg (fun i => back (p i) (A i))

omit [Nonempty T] in
theorem frame_sub (p : Orient T n) (A B : Fin n → CMatrix T) :
    frame p (fun i => A i - B i) = frame p A - frame p B := by
  simp only [frame,back_sub,avg_sub]

variable [NeZero n]

omit [Nonempty T] in
theorem frame_one (p : Orient T n) : frame p (fun _ => 1) = 1 := by
  simp only [frame,back_one,avg_const]

theorem frame_norm (p : Orient T n) (A : Fin n → CMatrix T) {r : ℝ}
    (h : ∀ i, ‖A i‖ ≤ r) : ‖frame p A‖ ≤ r :=
  avg_norm _ fun i => (back_norm _ _).trans (h i)

theorem frame_gap (p q : Orient T n) (A : Fin n → CMatrix T) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i, ‖A i‖ ≤ r) :
    hs (frame p A - frame q A) ≤ 2*r*gap p q := by
  rw [frame,frame,← avg_sub]
  apply avg_hs
  intro i
  exact (back_gap _ _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (h i) (by norm_num)) (gap_component _ _ i)
      (hs_nonneg _) (by positivity))

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
