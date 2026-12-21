import Accuracy.Optimal.Moments.Extra.Envelope

/-! # A uniform bound for the integral of a powered symbol -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

variable {k q d : ℕ} {c e : Bit} {X : Register} {L : Layers} {B t ℓ : ℝ}
  {ξ : Packed L k q X}

theorem VisibleFit.fee_charge (h : VisibleFit ℓ B ξ) (hb : 1 ≤ B) (hl : 1 ≤ ℓ)
    (p : Panel k ℓ) :
    Charge (fun x => p.fee x * readWeight ξ x) (overhead k * B) := by
  have hf := ((visible_law L k q X).premium p hl).energy ξ
  have hh (x : Sample k) : p.fee x * readWeight ξ x =
      energy (p.fee x • viewGram L k q X x) ξ := by rw [energy_scalar,readWeight,observed_gram]
  simp_rw [hh]
  refine ⟨hf.1,hf.2.le.trans (premium_bound p hl ?_ ?_)⟩
  · exact (mag_square_le _ h.start).trans (by simpa)
  intro G hG
  rw [energy,adjoint_pair]
  refine (Complex.re_le_norm _).trans ((mag_overlap _ _).trans ?_)
  exact (mul_le_mul (h.envelope _ hG) h.start (mag_nn _) (zero_le_one.trans hb)).trans_eq
    (mul_one _)

theorem VisibleFit.symbol_charge (h : VisibleFit ℓ B ξ) (hb : 1 ≤ B) (hl : 1 ≤ ℓ)
    (hc : c ≠ e) (r : Bool) (ht : 0 < t) (hd : (d:ℝ) ≤ t) (hd' : 0 < d)
    (hp : Real.exp (-t) * (overhead k * B) ≤ 1) :
    Charge (fun x => ‖outcome c e r x‖^d * readWeight ξ x) ((16*ℓ*t)^d) := by
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨p⟩ := Panel.exists_panel k hl'
  have hw : weight ξ ≤ 1 := by simpa using mag_square_le _ h.start
  have h₀ := (Charge.total ξ hw).add
    ((h.fee_charge hb hl p).times (Real.exp_pos (-t)).le)
  have hb' := h₀.times (show 0 ≤ (8*ℓ*t)^d by positivity)
  have h₁ (x : Sample k) : ‖outcome c e r x‖^d * readWeight ξ x ≤
      (8*ℓ*t)^d * (readWeight ξ x + Real.exp (-t) * (p.fee x * readWeight ξ x)) := by
    refine (mul_le_mul_of_nonneg_right (p.power_bound hl x hc r ht hd)
      (weight_nonneg (observed ξ x))).trans_eq ?_
    simp only [readWeight,mul_assoc,add_mul,one_mul]
  have hm := ((continuous_symbol k c e r).norm.pow d).aestronglyMeasurable.mul
    (observed_total ξ).1.aestronglyMeasurable
  have hf : Integrable (fun x => ‖outcome c e r x‖^d * readWeight ξ x)
      (standard (Data k × Data k)) := by
    refine hb'.int.mono' hm (Filter.Eventually.of_forall fun x => ?_)
    have hz : 0 ≤ readWeight ξ x := weight_nonneg _
    rw [Real.norm_of_nonneg (show 0 ≤ ‖outcome c e r x‖^d * readWeight ξ x by positivity)]
    exact h₁ x
  refine ⟨hf,(integral_mono hf hb'.int h₁).trans (hb'.bound.trans ?_)⟩
  rw [show 16*ℓ*t = 8*ℓ*t*2 by ring,mul_pow (8*ℓ*t) (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((show 1 + Real.exp (-t) * (overhead k * B) ≤ 2
    by linarith).trans (le_self_pow₀ (by norm_num) hd'.ne')) (by positivity)

end QuantumSwitch.Accuracy.Optimal.Moments
