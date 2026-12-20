import Accuracy.Lower.Frame.Stopping

/-!
# Dyadic estimate for nonorthogonal prefixes

Only the right half sees the entire left half as an additional term.
The two within-half terms therefore enter with coefficients one and
two. Their total coefficient three is strictly less than four, so a
quadratic remainder in the interval length absorbs all small scales.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

variable {n : ℕ} {X Y : Type} [Fintype Y]

def window (I : Finset (Fin n)) (a m : ℕ) := I.filter (fun i => a ≤ i.val ∧ i.val < a + m)

theorem mem_window {I : Finset (Fin n)} {a m : ℕ} {s : Fin n} :
    s ∈ window I a m ↔ s ∈ I ∧ a ≤ s.val ∧ s.val < a + m := Finset.mem_filter

theorem window_subset (I : Finset (Fin n)) (a m : ℕ) : window I a m ⊆ I :=
  Finset.filter_subset _ _

theorem window_card (I : Finset (Fin n)) (a m : ℕ) : (window I a m).card ≤ m := by
  have h : (window I a m).image Fin.val ⊆ Finset.Ico a (a+m) := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Ico.mpr (mem_window.mp hs).2
  have he := Finset.card_le_card h
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at he
  simpa using he

theorem window_all (I : Finset (Fin n)) {m : ℕ} (hm : n ≤ m) : window I 0 m = I := by
  ext s
  simp [mem_window, lt_of_lt_of_le s.isLt hm]

theorem window_double (I : Finset (Fin n)) (a m : ℕ) :
    window I a (2*m) = window I a m ∪ window I (a+m) m := by
  ext s
  by_cases hs : s ∈ I <;> simp [mem_window, hs]
  omega

theorem window_disjoint (I : Finset (Fin n)) (a m : ℕ) :
    Disjoint (window I a m) (window I (a+m) m) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  exact not_lt_of_ge (mem_window.mp ht).2.1 (mem_window.mp hs).2.2

theorem window_prior_left (I : Finset (Fin n)) (a m : ℕ) (v : Fin n → X → ℂ)
    {t : Fin n} (ht : t.val < a+m) :
    prior (window I a (2*m)) v t = prior (window I a m) v t := by
  unfold prior
  congr 1
  ext s
  by_cases hs : s ∈ I <;> simp [window, hs]
  omega

theorem window_prior_right (I : Finset (Fin n)) (a m : ℕ) (v : Fin n → X → ℂ)
    {t : Fin n} (ht : a+m ≤ t.val) :
    prior (window I a (2*m)) v t = (∑ s ∈ window I a m, v s) +
      prior (window I (a+m) m) v t := by
  have hd := (window_disjoint I a m).mono_right (Finset.filter_subset (fun s => s < t) _)
  rw [prior, prior, ← Finset.sum_union hd]
  congr 1
  ext s
  by_cases hs : s ∈ I <;> simp [window, hs]
  omega

def cost (I J : Finset (Fin n)) (L : Fin n → (X → ℂ) →ₗ[ℂ] (Y → ℂ)) (v : Fin n → X → ℂ)
    (a m : ℕ) : ℝ :=
  ∑ t ∈ window J a m, weight (L t (prior (window I a m) v t))

theorem cost_one (I J : Finset (Fin n)) (L : Fin n → (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (v : Fin n → X → ℂ) (a : ℕ) : cost I J L v a 1 = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  have he : prior (window I a 1) v t = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    obtain ⟨hs,hst⟩ := Finset.mem_filter.mp hs
    have h₁ := (mem_window.mp hs).2
    have h₂ := (mem_window.mp ht).2
    omega
  rw [he, map_zero, weight_zero]

theorem cost_double (I J : Finset (Fin n)) (L : Fin n → (X → ℂ) →ₗ[ℂ] (Y → ℂ))
    (v : Fin n → X → ℂ) (a m : ℕ) : cost I J L v a (2*m) ≤
      cost I J L v a m + 2 * ((∑ t ∈ window J (a+m) m, weight (L t (∑ s ∈ window I a m, v s))) +
        cost I J L v (a+m) m) := by
  rw [cost, window_double J, Finset.sum_union (window_disjoint J a m)]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro t ht
    rw [window_prior_left I a m v (mem_window.mp ht).2.2]
  · rw [cost, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [window_prior_right I a m v (mem_window.mp ht).2.1, map_add]
    exact weight_add_le _ _

theorem next_power_two {n : ℕ} (hn : 0 < n) :
    ∃ b : ℕ, n ≤ 2^b ∧ 2^b ≤ 2*n := by
  have h : ∃ b : ℕ, n ≤ 2^b := ⟨n,(Nat.lt_two_pow_self).le⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases he : Nat.find h with
  | zero => simp; omega
  | succ b =>
    have hb := Nat.find_min h (show b < Nat.find h by omega)
    rw [pow_succ]
    omega

theorem dyadic {I J : Finset (Fin n)} {L : Fin n → (X → ℂ) →ₗ[ℂ] (Y → ℂ)}
    {v : Fin n → X → ℂ} {k : ℕ} {C : ℝ} (hC : 0 ≤ C) (hn : 0 < n) (hk : k^2 ≤ n)
    (h : ∀ a m : ℕ, (∑ t ∈ window J (a+m) m, weight (L t (∑ s ∈ window I a m, v s))) ≤
      C * m * (m+(k : ℝ))^2) :
    (∑ t ∈ J, weight (L t (prior I v t))) ≤ 48 * C * (n : ℝ)^3 := by
  have hi (b a : ℕ) : cost I J L v a (2^b) ≤
      4 * C * ((2^b : ℕ) : ℝ)^2 * (((2^b : ℕ) : ℝ) + (k : ℝ)^2) := by
    induction b generalizing a with
    | zero =>
      rw [pow_zero, cost_one]
      positivity
    | succ b ih =>
      let m := 2^b
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
      refine (cost_double I J L v a m).trans ?_
      have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ (2:ℕ)^b from Nat.one_le_iff_ne_zero.mpr (by positivity))
      have hp : 0 ≤ C * m * ((m : ℝ) - k)^2 := by positivity
      have hq := mul_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg m)) (sub_nonneg.mpr hm))
        (sq_nonneg (k : ℝ))
      have hr : 0 ≤ C * (m : ℝ)^3 := by positivity
      change _ ≤ 4 * C * (2 * (m : ℝ))^2 * (2 * m + (k : ℝ)^2)
      linarith only [h a m, ih a, ih (a+m), hp, hq, hr]
  obtain ⟨b,hb,hb'⟩ := next_power_two hn
  have he := hi b 0
  rw [cost, window_all _ hb, window_all _ hb] at he
  refine he.trans ?_
  have hu : ((2^b : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast hb'
  have hv : (k : ℝ)^2 ≤ n := by exact_mod_cast hk
  calc
    _ ≤ 4 * C * (2 * (n : ℝ))^2 * (2 * n + (n : ℝ)) := by gcongr
    _ = _ := by ring

end QuantumSwitch.Accuracy.Lower.Frame
