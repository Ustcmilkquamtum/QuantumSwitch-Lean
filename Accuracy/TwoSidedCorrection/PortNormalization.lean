import Accuracy.TwoSidedCorrection.PortStatistics
import Accuracy.TwoSidedCorrection.EstimatedEdges

/-!
# Renormalization of the clipped singular values

The sixth moment of H is bounded before the second and fourth moments
are extracted. In particular the constants have no dependence on d.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Auxiliary

noncomputable section

variable {d n : ℕ} {w z : YoungDiagram → ℝ} {δ β : ℝ}

def beta (d n : ℕ) (w z : YoungDiagram → ℝ) :=
  Real.sqrt (law d n w (fun p => cap (singular d w z p) ^ 2))

def deviation (d : ℕ) (w z : YoungDiagram → ℝ) (β : ℝ) (p : Edge) :=
  β⁻¹ * cap (singular d w z p) - 1

def hMoment (d n : ℕ) (w z : YoungDiagram → ℝ) (β : ℝ) :=
  law d n w (fun p => deviation d w z β p ^ 2) / 2

def fourthMoment (d n : ℕ) (w z : YoungDiagram → ℝ) (β : ℝ) :=
  law d n w (fun p => deviation d w z β p ^ 4)

theorem beta_sq : beta d n w z ^ 2 = law d n w (fun p => cap (singular d w z p) ^ 2) :=
  Real.sq_sqrt (law_nonneg (fun _ _ => sq_nonneg _))

theorem hMoment_nonneg : 0 ≤ hMoment d n w z β :=
  div_nonneg (law_nonneg (fun _ _ => sq_nonneg _)) zero_le_two

theorem fourthMoment_nonneg : 0 ≤ fourthMoment d n w z β :=
  law_nonneg (fun _ _ => by positivity)

theorem hMoment_twice :
    2 * hMoment d n w z β = law d n w (fun p => deviation d w z β p ^ 2) := by
  rw [hMoment, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem mean_deviation (h1 : law d n w (fun _ => 1) = 1) (hb : 0 < beta d n w z) :
    law d n w (deviation d w z (beta d n w z)) =
      -hMoment d n w z (beta d n w z) := by
  let b := beta d n w z
  let f := deviation d w z b
  have ha : law d n w (fun p => (f p ^ 2 + 2 * f p) + 1) = 1 := by
    have he : (fun p => (f p ^ 2 + 2 * f p) + 1) =
        (fun p => (b ^ 2)⁻¹ * cap (singular d w z p) ^ 2) := by
      funext p
      simp only [f, deviation, ← inv_pow]
      ring
    rw [he, law_scale, ← beta_sq, inv_mul_cancel₀ (pow_ne_zero 2 hb.ne')]
  rw [law_add, law_add, law_scale, h1] at ha
  change law d n w f = -(law d n w (fun p => f p ^ 2) / 2)
  linarith

theorem beta_inv {β : ℝ} (hb : 1/2 ≤ β) : 0 < β⁻¹ ∧ β⁻¹ ≤ 2 := by
  have hp : 0 < β := by linarith
  exact ⟨by positivity, (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)⟩

theorem Chosen.deviation_bound (h : Chosen d n w z δ) (hb : 1/2 ≤ β) (p : Edge) :
    |deviation d w z β p| ≤ 4 := by
  obtain ⟨hp,hu⟩ := beta_inv hb
  obtain ⟨ha,hc⟩ := cap_range (h.nonneg p)
  rw [deviation, abs_le]
  constructor
  · linarith [mul_nonneg hp.le ha]
  · linarith [mul_le_mul hu hc ha zero_le_two]

theorem normalized_sixth (s : ℝ) (hb : 1/2 ≤ β) (hd : |β-1| ≤ 2 * δ) :
    (β⁻¹ * cap s - 1) ^ 6 ≤
      4096 * ((cap s - 1) ^ 6 + (2 * δ) ^ 6) := by
  obtain ⟨hp,hu⟩ := beta_inv hb
  have hβ : 0 < β := by linarith
  have he : β⁻¹ * cap s - 1 = β⁻¹ * ((cap s - 1) + (1 - β)) := by
    rw [sub_add_sub_cancel, mul_sub, inv_mul_cancel₀ hβ.ne']
  have hg : (1 - β) ^ 6 ≤ (2 * δ) ^ 6 := by
    rw [← Even.pow_abs (by decide : Even 6), abs_sub_comm]
    exact pow_le_pow_left₀ (abs_nonneg _) hd _
  rw [he, mul_pow, show (4096 : ℝ) = 2 ^ 6 * 64 by norm_num, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ hp.le hu _)
    ((sixth_add _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg) (by norm_num)))
    (by positivity) (by positivity)

theorem Chosen.deviation_sixth (h : Chosen d n w z δ) (hd : 0 < d) (hb : 1/2 ≤ β)
    (he : |β-1| ≤ 2 * δ) :
    law d n w (fun p => deviation d w z β p ^ 6) ≤ 266240 * δ ^ 6 := by
  refine (law_mono (d := d) (n := n) (w := w)
    (fun p _ => normalized_sixth (singular d w z p) hb he)).trans ?_
  rw [law_scale, law_add, law_const (h.law_one hd)]
  refine (mul_le_mul_of_nonneg_left (add_le_add h.capped le_rfl) (by norm_num :
    (0 : ℝ) ≤ 4096)).trans ?_
  exact le_of_eq (by ring)

theorem Chosen.rate (h : Chosen d n w z δ) (hd : 0 < d)
    (hb : 1/2 ≤ β) (he : |β-1| ≤ 2 * δ) {C t : ℝ} (ht : 0 < t) (hsmall : t ≤ 1)
    (hc : 1 ≤ C) (hr : δ = C * t) :
    MomentRate (hMoment d n w z β) (fourthMoment d n w z β) t (8192 * C ^ 2) := by
  have hC : 0 < C := by linarith
  have hδ : 0 < δ := by rw [hr]; positivity
  have hs := h.deviation_sixth hd hb he
  have hm {k : ℕ} (hk : k ≤ 6) := law_lower_power (h.law_one hd) hδ hs hk
  refine ⟨ht.le, hsmall, by positivity, ?_, ?_⟩
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [hMoment_twice]
    have hs₂ := hm (by decide : 2 ≤ 6)
    simp only [sq_abs] at hs₂
    refine hs₂.trans ?_
    rw [hr]
    calc
      _ ≤ (8192 * C * t) ^ 2 := by nlinarith [sq_nonneg (C * t)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith : C ≤ C^2)
          (by norm_num)) ht.le) _
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hs₄ := hm (by decide : 4 ≤ 6)
    simp only [Even.pow_abs (by decide : Even 4)] at hs₄
    refine (mul_le_mul_of_nonneg_left hs₄ (by norm_num : (0 : ℝ) ≤ 180)).trans ?_
    rw [hr]
    nlinarith [show 0 ≤ C ^ 4 * t ^ 4 by positivity]

end

end QuantumSwitch.Accuracy.TwoSided.Ports
