import Accuracy.Optimal.Moments.WordControl

/-! # Recover the two physical normalizations of the interference powers -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

set_option maxHeartbeats 650000
variable {k q m : ℕ} [NeZero k] {c e : Bit} {A r B : ℝ} {P : Chain k q}
  {L : Layers} {a : L.Rows (Data k)} {ξ : Packed L k q P.Last}
def rescalePair (A : ℝ) := 16*A * enlargement A

theorem rescalePair_pos (ha : 1 ≤ A) : 0 < rescalePair A :=
  mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (enlargement_ge ha))

theorem scale_at_load (ha : 1 ≤ A) (hL : 1 ≤ load q k) :
    sizeScale k (width A (load q k)) = (16*A)*(q:ℝ) := by
  rw [sizeScale,width_sq ha hL,← load_id (k := k) q]
  ring

theorem scale_match (ha : 1 ≤ A) (hL : 1 ≤ load q k)
    {ω : ℂ} (ho : ‖ω‖ = 1) :
    ‖(ω / (q:ℂ)) / (rescalePair A : ℂ)‖ =
      strength k (width A (load q k)) A (constantRate A) := by
  rw [norm_div,norm_div,ho,Complex.norm_natCast,Complex.norm_real,
    Real.norm_of_nonneg (rescalePair_pos ha).le,strength,scale_at_load ha hL]
  unfold rescalePair enlargement
  ring

omit [NeZero k] in
theorem scaled_pair {H : Type} [Fintype H] [DecidableEq H] (C : Couple k H)
    (X : Register) (v : X × H → ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) (c e : Bit) (m : ℕ) :
    mag (orbit (C.balanced c e z) v m) =
      s^m * mag (orbit (C.balanced c e (z / (s:ℂ))) v m) := by
  have h : C.balanced c e z = (s : ℂ) • C.balanced c e (z / (s:ℂ)) := by
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [Couple.balanced,Couple.balanced,smul_add,smul_smul,smul_smul,map_div₀,Complex.conj_ofReal,
      mul_div_cancel₀ _ hs',mul_div_cancel₀ _ hs']
  rw [h,orbit,lift_scale,smul_pow,Matrix.smul_mulVec,mag_scale,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  rfl

end QuantumSwitch.Accuracy.Optimal.Moments
