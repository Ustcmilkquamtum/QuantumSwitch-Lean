import Accuracy.Optimal.Moderate.Upper.Model

/-! # Choosing both thresholds and both first-row cutoffs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate.Upper
open Thresholds

set_option maxHeartbeats 1200000

variable {k n : ℕ} {L p ε : ℝ} (E : Band k n L p ε)

namespace Band

include E

theorem cutoff {a : ℝ} (ha : 1 ≤ a) {m : ℕ} (hm : (m : ℝ) ≤ 130*k*a) :
    Flow.factor k (10^40*m) ≤ 10^47*a := by
  have h : (Flow.limit (10^40*m) : ℝ) ≤ 2048*(10^40*m : ℝ) := by
    exact_mod_cast Nat.sub_le (2048*(10^40*m)) 1
  rw [Flow.factor,div_le_iff₀ E.dim_pos]
  linarith only [h,hm,mul_le_mul_of_nonneg_left ha E.dim_pos.le,E.dim_pos]

theorem choose : ∃ R : Thresholds k, ∃ H : Limits R n p, Design H L := by
  have hk := E.dim_pos
  have hL := E.lower
  have hkL : (k:ℝ) ≤ k*L := le_mul_of_one_le_right hk.le hL
  have hn : 0 < n := by exact_mod_cast zero_lt_one.trans_le E.slots_pos
  have hkn : 0 < k := by exact_mod_cast hk
  let h := ⌈128*(k : ℝ)*L⌉₊
  have hh : 128*(k:ℝ)*L ≤ h := Nat.le_ceil _
  have hh' : (h:ℝ) ≤ 129*k*L := by
    have he : (h:ℝ) < 128*k*L+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [he,hkL,E.dim]
  have hh2 : 2*k ≤ h := by
    have he : 2*(k:ℝ) ≤ h := by linarith only [hh,hkL,hk]
    exact_mod_cast he
  let R : Thresholds k :=
    ⟨10^40*h,10^40*k,
      (by exact (show k ≤ h by omega).trans (Nat.le_mul_of_pos_left h (by positivity))),
      Nat.le_mul_of_pos_left k (by positivity)⟩
  have he : R.Enough n (4*k^2) ((k:ℝ)/10^38) := by
    simp only [Enough,R,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    constructor
    · linarith only [E.slots,mul_le_mul_of_nonneg_left hh hk.le,
        mul_le_mul_of_nonneg_left hL (sq_nonneg (k:ℝ)),sq_nonneg (k:ℝ)]
    · linarith only [sq_nonneg (k:ℝ)]
  let H : Limits R n p := {
    time := ⟨0,hn⟩
    g := 128*k
    h := h
    count := 4*k^2
    rank := (k:ℝ)/10^38
    hp := E.positive.le
    hu := E.unit
    hg := by positivity
    hh := by omega
    first := ⟨by omega,by
      simp only [rate,ite_true]
      linarith only [E.slots,mul_le_mul_of_nonneg_left hh hk.le,hk]⟩
    second := ⟨by omega,by
      simp only [rate,show (1:Lower.Bit) ≠ 0 by decide,ite_false,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [E.paid,hk]⟩
    enough := he
    rank_pos := by positivity
    count_ge := Nat.mul_le_mul_left _ (le_self_pow₀ hkn (by decide : 2 ≠ 0))
    count_rate := by
      simp only [rate,show (1:Lower.Bit) ≠ 0 by decide,ite_false,Nat.cast_mul,
        Nat.cast_pow,Nat.cast_ofNat]
      linarith only [E.paid,sq_nonneg (k:ℝ)] }
  refine ⟨R,H,?_⟩
  constructor
  · change Flow.factor k (10^40*h) ≤ _
    exact E.cutoff hL (by linarith only [hh',hkL,hk])
  · change Flow.factor k (10^40*k) ≤ _
    simpa using E.cutoff (a := 1) le_rfl (m := k) (by linarith only [hk])
  · rw [div_le_iff₀ (by positivity)]
    change (k:ℝ)^2 + h ≤ _
    linarith only [hh',mul_le_mul_of_nonneg_left E.upper hk.le,sq_nonneg (k:ℝ)]
  · rw [Thresholds.width,div_le_iff₀ (by positivity)]
    change (k:ℝ)*(k/10^38)+h ≤ _
    linarith only [hh',mul_le_mul_of_nonneg_left E.upper hk.le,sq_nonneg (k:ℝ)]
  · rw [div_le_iff₀ hk]
    change (k:ℝ) + ↑(128*k) ≤ _
    push_cast
    linarith
  · rw [div_le_iff₀ hk]
    change (k:ℝ) + h ≤ _
    linarith only [hh',hkL]

end Band

end QuantumSwitch.Accuracy.Optimal.Moderate.Upper
