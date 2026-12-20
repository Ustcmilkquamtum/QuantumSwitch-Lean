import Accuracy.TwoSidedCorrection.PortGram

/-!
# Scalar clipping and normalization estimates

A sixth moment suffices both for the discarded amplitude and for the
moments of the normalized correction. All estimates are uniform in d.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Ports

open Finset

noncomputable section

variable {d n : ℕ} {w z : YoungDiagram → ℝ} {δ : ℝ}

theorem law_add (f g : Edge → ℝ) :
    law d n w (fun p => f p + g p) = law d n w f + law d n w g := by
  simp only [law, mul_add, sum_add_distrib]

theorem law_sub (f g : Edge → ℝ) :
    law d n w (fun p => f p - g p) = law d n w f - law d n w g := by
  simp only [law, mul_sub, sum_sub_distrib]

theorem law_scale (c : ℝ) (f : Edge → ℝ) :
    law d n w (fun p => c * f p) = c * law d n w f := by
  simp only [law, Finset.mul_sum, mul_left_comm c]

theorem law_mono {f g : Edge → ℝ} (h : ∀ p ∈ edges d n w, f p ≤ g p) :
    law d n w f ≤ law d n w g :=
  sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (h p hp) probability_nonneg)

theorem law_nonneg {f : Edge → ℝ} (h : ∀ p ∈ edges d n w, 0 ≤ f p) :
    0 ≤ law d n w f :=
  sum_nonneg (fun p hp => mul_nonneg probability_nonneg (h p hp))

theorem law_const (h : law d n w (fun _ => 1) = 1) (c : ℝ) : law d n w (fun _ => c) = c := by
  simpa only [h, mul_one] using (law_scale (d := d) (n := n) (w := w) c (fun _ => 1))

def cap (s : ℝ) := min s 2

theorem cap_range {s : ℝ} (hs : 0 ≤ s) : 0 ≤ cap s ∧ cap s ≤ 2 :=
  ⟨le_min hs zero_le_two, min_le_right _ _⟩

theorem cap_distance (s : ℝ) : (cap s - 1) ^ 6 ≤ (s - 1) ^ 6 := by
  unfold cap
  rcases le_total s 2 with hs|hs
  · rw [min_eq_left hs]
  rw [min_eq_right hs]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) _

theorem cap_error (s : ℝ) : (cap s - s) ^ 2 ≤ (s - 1) ^ 6 := by
  rcases le_total s 2 with hs|hs
  · rw [cap, min_eq_left hs, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  rw [cap, min_eq_right hs, sub_sq_comm]
  exact (pow_le_pow_left₀ (by linarith : 0 ≤ s - 2) (by linarith : s - 2 ≤ s - 1) 2).trans
    (pow_le_pow_right₀ (by linarith) (by decide))

theorem sixth_add (x y : ℝ) : (x + y) ^ 6 ≤ 64 * (x ^ 6 + y ^ 6) := by
  have hx : |x| ^ 6 = x ^ 6 := by rw [Even.pow_abs (by decide : Even 6)]
  have hy : |y| ^ 6 = y ^ 6 := by rw [Even.pow_abs (by decide : Even 6)]
  have hz : |x+y| ^ 6 = (x+y) ^ 6 := by rw [Even.pow_abs (by decide : Even 6)]
  rw [← hz, ← hx, ← hy]
  have h : |x+y| ≤ 2 * max |x| |y| :=
    (abs_add_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (pow_le_pow_left₀ (abs_nonneg _) h 6).trans ?_
  rw [mul_pow, show (2 : ℝ) ^ 6 = 64 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (by positivity)

theorem lower_power {k : ℕ} (hk : k ≤ 6) (hδ : 0 < δ) (x : ℝ) :
    |x| ^ k ≤ δ ^ k + (δ ^ (6-k))⁻¹ * x ^ 6 := by
  rcases le_total |x| δ with h|h
  · exact (pow_le_pow_left₀ (abs_nonneg _) h k).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h (6-k)) (by positivity)).trans ?_
  rw [← pow_add, Nat.add_sub_of_le hk, Even.pow_abs (by decide : Even 6)]

theorem law_lower_power {f : Edge → ℝ} {C : ℝ} (h1 : law d n w (fun _ => 1) = 1)
    (hδ : 0 < δ) (hm : law d n w (fun p => f p ^ 6) ≤ C * δ ^ 6)
    {k : ℕ} (hk : k ≤ 6) :
    law d n w (fun p => |f p| ^ k) ≤ (1+C) * δ ^ k := by
  refine (law_mono (d := d) (n := n) (w := w) (fun p _ => lower_power hk hδ (f p))).trans ?_
  rw [law_add, law_const h1, law_scale]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))).trans ?_
  rw [add_mul, one_mul]
  have he : δ ^ 6 = δ ^ (6-k) * δ ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [he]
  exact le_of_eq (by field_simp)

structure Chosen (d n : ℕ) (w z : YoungDiagram → ℝ) (δ : ℝ) : Prop where
  count : d ^ 2 ≤ n+1
  family : Family d (n+1) w
  shorter : Family d n z
  wpos : ∀ ν, 0 ≤ w ν
  zpos : ∀ ν, 0 ≤ z ν
  normalized : mass (n+1) w = 1
  sixth : law d n w (fun p => (singular d w z p - 1) ^ 6) ≤ δ ^ 6
  missing : loss d n w z ≤ δ ^ 6

theorem Chosen.law_one (h : Chosen d n w z δ) (hd : 0 < d) :
    law d n w (fun _ => 1) = 1 :=
  (Ports.law_one h.family hd).trans h.normalized

theorem Chosen.nonneg (h : Chosen d n w z δ) (p : Edge) : 0 ≤ singular d w z p := by
  have hw := h.wpos p.1
  have hz := h.zpos (Young.shrink p.1 p.2)
  unfold singular ratioAt
  positivity

theorem Chosen.truncate (h : Chosen d n w z δ) :
    law d n w (fun p => (cap (singular d w z p) - singular d w z p) ^ 2) ≤ δ ^ 6 :=
  (law_mono (fun p _ => cap_error (singular d w z p))).trans h.sixth

theorem Chosen.capped (h : Chosen d n w z δ) :
    law d n w (fun p => (cap (singular d w z p) - 1) ^ 6) ≤ δ ^ 6 :=
  (law_mono (fun p _ => cap_distance (singular d w z p))).trans h.sixth

theorem Chosen.capped_second (h : Chosen d n w z δ) (hd : 0 < d) (hδ : 0 < δ) :
    law d n w (fun p => (cap (singular d w z p) - 1) ^ 2) ≤ 2 * δ ^ 2 := by
  have he := law_lower_power (f := fun p => cap (singular d w z p) - 1) (C := 1)
    (h.law_one hd) hδ (by rw [one_mul]; exact h.capped) (by decide : 2 ≤ 6)
  simpa only [sq_abs, one_add_one_eq_two] using he

end

end QuantumSwitch.Accuracy.TwoSided.Ports
