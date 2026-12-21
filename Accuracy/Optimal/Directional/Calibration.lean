import Accuracy.Optimal.Directional.AllLoads
import Accuracy.Optimal.Shared.Calibration

/-!
# One choice of calibration constants for every positive k

Lemma S5.10 only needs the product estimate and the companion helper
bounds. The physical implementation uses the full calibration code.
Below the dimension threshold of the eight-orientation construction,
a smaller loss fraction forces each admissible projection to be the
identity. The identity code then suffices with a larger fixed bound.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Directional

open QIT Matrix Lower Lower.Frame Moments Shared Precision
open scoped ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K n q : ℕ}

variable {c c' H H' : ℝ} [NeZero k] [NeZero K]

omit [NeZero k] in
theorem no_loss {P : CMatrix (Fin k)} (h : FactorCut P c) (hc : c * k < 1) :
    P = 1 := by
  have he : (1-P).rank < 1 := by exact_mod_cast h.loss.trans_lt hc
  have hp := (Calibration.cut_proj h).one_sub
  have ht := proj_trace hp
  rw [show (1-P).rank = 0 by omega,Nat.cast_zero] at ht
  have ha := hp.nonneg.posSemidef
  have hi := (Complex.nonneg_iff.mp ha.trace_nonneg).2
  have hz : (1-P).trace = 0 := Complex.ext ht hi.symm
  exact (sub_eq_zero.mp (ha.trace_eq_zero_iff.mp hz)).symm

omit [NeZero k] in
theorem pair_weight {x v : Fin k → ℂ} (hx : weight x = 1) (hv : weight v = 1) :
    weight (pairVector x v) = 1 := by
  unfold weight at *
  simp only [Fintype.sum_prod_type,pairVector,norm_mul,mul_pow,← Finset.mul_sum,hv,mul_one,hx]

theorem identity_code (hc : c*k < 1) (hh : 1 ≤ H) (hk : Real.sqrt k ≤ H) :
    CalibrationCode (fun _ : Fin K => (1 : Haar.Frame (Lower.Frame.Pair k))) c H := by
  refine ⟨rfl,?_⟩
  intro P Q hP hQ
  have hp (a : Fin K) := no_loss (hP a) hc
  have hq (a : Fin K) := no_loss (hQ a) hc
  refine ⟨fun _ => 1,fun _ => 1,?_,?_,?_,?_,?_⟩
  · intro a
    rw [hp,hq,Matrix.one_kronecker_one,Matrix.one_mul]
  · change ∑ _ : Fin K, (1 : CMatrix (Lower.Frame.Pair k))ᴴ * 1 = _
    rw [Matrix.conjTranspose_one,Matrix.one_mul,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ]
  · intro a
    rwa [norm_one]
  · intro a
    rwa [norm_one]
  · intro a d x y u v hx hy hu hv
    have hi : 1 ≤ H / Real.sqrt k := (one_le_div (Real.sqrt_pos_of_pos (by exact_mod_cast NeZero.pos k))).mpr hk
    have ht := overlap_le (pair_weight hx hy).le (pair_weight hu hv).le
    rw [Real.sqrt_one,mul_one] at ht
    rw [orientationError,hp,hq,Matrix.one_kronecker_one,one_smul]
    change ‖overlap _ (((1 : CMatrix (Lower.Frame.Pair k)) * 1ᴴ -
      if a = d then 1 else 0) *ᵥ _)‖ ≤ _
    rw [Matrix.conjTranspose_one,Matrix.mul_one]
    by_cases h : a = d
    · rw [ite_eq_left h,sub_self,Matrix.zero_mulVec,overlap_zero_right,norm_zero]
      exact zero_le_one.trans hi
    rw [ite_eq_right h,sub_zero,Matrix.one_mulVec]
    exact ht.trans hi

omit [NeZero k] in
theorem weaken {O : Angles k K} (h : CalibrationCode O c H)
    (hc : c' ≤ c) (hh : H ≤ H') : CalibrationCode O c' H' := by
  refine ⟨h.1,?_⟩
  intro P Q hP hQ
  have mono {M : CMatrix (Fin k)} (hm : FactorCut M c') : FactorCut M c :=
    ⟨hm.adjoint,hm.square,hm.loss.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩
  obtain ⟨D,t,hd⟩ := h.2 P Q (fun a => mono (hP a)) (fun a => mono (hQ a))
  exact ⟨D,t,hd.range,hd.exact_sum,fun a => (hd.bounded a).trans hh,
    fun a => (hd.scalar a).trans hh,fun a d x v w u hx hv hw hu =>
    (hd.product a d x v w u hx hv hw hu).trans
      (div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _))⟩

theorem calibration_all :
    ∃ c H : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 1 ≤ H ∧
      ∀ (k : ℕ) [NeZero k], ∃ O : Angles k 8, CalibrationCode O c H := by
  obtain ⟨c,H,hc,hc',hh,k₀,h⟩ := Calibration.eight
  let b := min c (1 / ((k₀:ℝ)+1))
  let D := max H (Real.sqrt k₀)
  have hd : 1 ≤ D := hh.trans (le_max_left _ _)
  refine ⟨b,D,lt_min hc (by positivity),(min_le_left _ _).trans hc',hd,?_⟩
  intro k _
  by_cases hk : k₀ ≤ k
  · obtain ⟨O,ho⟩ := h k hk
    exact ⟨O,weaken ho (min_le_left _ _) (le_max_left _ _)⟩
  have hl : (k:ℝ) < k₀ := by exact_mod_cast Nat.lt_of_not_le hk
  have he : b * k < 1 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg k)).trans_lt ?_
    rw [one_div,inv_mul_lt_iff₀ (by positivity)]
    linarith
  exact ⟨_,identity_code he hd ((Real.sqrt_le_sqrt hl.le).trans (le_max_right _ _))⟩

end QuantumSwitch.Accuracy.Optimal.Directional
