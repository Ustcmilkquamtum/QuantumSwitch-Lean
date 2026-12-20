import Paper.Lower.Estimate.Scaling

/-! # The width condition and the polynomial degree error for a subquadratic budget -/

open Filter Topology
noncomputable section
namespace QuantumSwitch.Paper.Lower.Estimate

variable {d q r j : ℕ → ℕ} {t ε : ℝ}

theorem Subquadratic.width (h : Subquadratic d q) (C : ℝ) (ht : 0 < t)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 t))
    (hjd : Tendsto (fun n => (j n:ℝ) / d n) atTop (𝓝 (t^2))) :
    ∀ᶠ n in atTop, Environment.Wide C (q n) (r n) (j n+1) := by
  have hw := (h.sqrt_zero.add (h.scaled ht hrd)).const_mul (64*(C+1))
  rw [add_zero,mul_zero] at hw
  have hx := hw.eventually_lt hjd (by positivity)
  filter_upwards [hx,h.dim.eventually (eventually_gt_atTop 0)] with n hn hd
  change 64*(C+1) * (Real.sqrt (q n) / d n + (q n:ℝ) / r n / d n) < (j n:ℝ) / d n at hn
  rw [← add_div,← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)] at hn
  unfold Environment.Wide
  exact hn.le.trans (by simp)

theorem Subquadratic.admissible (h : Subquadratic d q) (hε : 0 ≤ ε)
    (C : ℝ) (ht : 0 < t) (hu : t ≤ 1/2) :
    ∀ᶠ n in atTop, let r := fraction d t n
                   let j := fraction (fraction d t) t n
                   1000 ≤ r ∧ r ≤ d n ∧ Admissible ε t t C (d n) r (q n) j := by
  have hr := fraction_large h.dim ht
  have hrd := fraction_ratio h.dim ht
  have hjd := compose_ratio hr hrd (fraction_ratio hr ht)
  filter_upwards [hr.eventually (eventually_ge_atTop 1000), h.width C ht hrd hjd] with n hn hw
  have ht' : t ≤ 1 := by linarith
  exact ⟨hn,fraction_le d ht' n,hε,ht,ht',ht,ht',by omega,h.budget n,hw,
    fraction_half (fraction d t) ht hu (n := n) (by omega)⟩

theorem Subquadratic.degree_zero (h : Subquadratic d q) (ht : 0 < t)
    (hrd : Tendsto (fun n => (r n:ℝ) / d n) atTop (𝓝 t)) :
    Tendsto (fun n => Haar.degreeCost (d n * r n) (q n) (q n)) atTop (𝓝 0) := by
  have hs := h.scaled ht hrd
  have he := (hs.add hs).add (hs.pow 2)
  norm_num at he
  refine he.congr fun n => ?_
  simp only [Haar.degreeCost,Nat.cast_mul,div_div,add_div,div_pow,
    mul_comm (r n:ℝ),← sq]

end QuantumSwitch.Paper.Lower.Estimate
