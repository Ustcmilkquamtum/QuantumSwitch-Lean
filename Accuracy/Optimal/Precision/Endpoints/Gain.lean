import Accuracy.Optimal.Precision.Endpoints.Top
import Accuracy.Optimal.Precision.SlotScale

/-! # The two normalizing factors cancel the dimension in the projected estimate -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared Shared.ColumnSite
namespace Head

variable {k K q R : ℕ}

variable [NeZero k] {H : ℝ} {P Q : CMatrix (Tape k q)}
variable {D : Type} [Fintype D] [DecidableEq D]

def endOp (D : Type) [DecidableEq D] (k q : ℕ) (c e : Bit) (z : ℂ) :=
  factor k z • adjoin (regroup k q D) (stream k q c e)

theorem raw_price (c e : Bit) (z : ℂ) :
    Bound (‖z‖^2 * q^2) (endOp D k q c e z) := by
  have ht := (adjoin.bound (regroup k q D) (crude c e)).scalar (factor k z)
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  apply ht.mono
  apply le_of_eq
  rw [factor,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  field_simp

theorem projected_price (s : SlotScale q k) (hH : 1 ≤ H)
    (h : GoodTape 1 (H*k*load q k) P Q) (c e : Bit) (z : ℂ) :
    Bound (‖z‖^2 * (H * load q k)^2) (endOp D k q c e z * plane D P) := by
  have hL := s.pos_load
  have hP : Bound 1 (window P) :=
    (Bound.projection _ h.before.isSelfAdjoint h.before.isIdempotentElem.eq).tensor_right.tensor_left
  have ht : Bound (((k:ℝ)*(H*k*load q k))^2) (stream k q c e * window P) := by
    intro v
    rw [← Matrix.mulVec_mulVec]
    have hh : window P * window P = window P := by
      simp only [window,← Matrix.mul_kronecker_mul,Matrix.one_mul,h.before.isIdempotentElem.eq]
    refine (on_tape c e h (by positivity) _ (by rw [Matrix.mulVec_mulVec,hh])).trans ?_
    exact mul_le_mul_of_nonneg_left ((hP v).trans_eq (one_mul _)) (sq_nonneg _)
  rw [endOp,plane,Matrix.smul_mul,adjoin.mul]
  apply ((adjoin.bound _ ht).scalar _).mono
  apply le_of_eq
  rw [factor,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  have hk := s.pos
  field_simp

def priceTag (z : ℂ) (H : ℝ) := 1 + 2 * ‖z‖^2 * (H^2+1)

theorem collect (s : SlotScale q k) (hH : 1 ≤ H)
    (h : GoodTape 1 (H*k*load q k) P Q) (c e : Bit) (z : ℂ)
    {x : Batch k q D → ℂ} (hx : Fits (plane D P) x ((q:ℝ)^64)⁻¹) :
    weight (endOp D k q c e z *ᵥ x) ≤ priceTag z H * scale k q := by
  let T := endOp D k q c e z
  let W := plane D P
  have he : T *ᵥ x = (T * W) *ᵥ x + T *ᵥ ((1-W) *ᵥ x) := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
      add_sub_cancel]
  have hp := (projected_price (D := D) s hH h c e z x).trans
    (mul_le_mul_of_nonneg_left hx.all (by positivity))
  have hs := (raw_price (D := D) (k := k) (q := q) c e z ((1-W) *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left hx.excess (by positivity))
  change weight (T *ᵥ x) ≤ _
  rw [he]
  refine (weight_add_le _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add hp hs)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  have hq : (q:ℝ)^2 * ((q:ℝ)^64)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (pow_pos s.slots_pos _)]
    exact pow_le_pow_right₀ s.slots (by decide)
  have hL := s.pos_load
  have hl : 1 ≤ load q k ^ 2 := one_le_pow₀ s.one
  have ht : load q k ^ 2 ≤ scale k q :=
    le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left (sq_nonneg _) s.base)
  calc
    _ ≤ 2 * (‖z‖^2 * (H * load q k)^2 * 1 + ‖z‖^2 * (load q k ^ 2)) := by
      rw [mul_assoc (‖z‖^2) ((q:ℝ)^2)]
      gcongr
      exact hq.trans hl
    _ ≤ priceTag z H * (load q k ^ 2) := by
      rw [priceTag]
      linarith only [sq_nonneg (load q k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by unfold priceTag; positivity)


end Head

end QuantumSwitch.Accuracy.Optimal.Precision
