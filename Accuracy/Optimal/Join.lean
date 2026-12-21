import Accuracy.Optimal.Ranges

/-!
# Combining the two padded experiments

Both experiments can be used at the dimension of the second one.
The two padding factors in this argument are absolute. All inequalities
are stated for a *single* value of ε, with constants chosen beforehand.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal

private theorem clear_load {k q : ℕ} {a ε : ℝ} (hk : 0 < k)
    (h : a ≤ (load q k)^3 * ε) :
    a * (k : ℝ)^6 ≤ (q : ℝ)^3 * ε := by
  apply (le_div_iff₀ (by positivity : 0 < (k : ℝ)^6)).mp
  convert h using 1
  unfold load
  rw [div_pow, ← pow_mul]
  ring

private theorem sqrt_covered {k δ : ℝ} (hk : 1 ≤ k) (hδ : 0 < δ)
    (h : (1/δ)^2 ≤ k) : Real.sqrt k ≤ δ*k ∧ 1 ≤ δ*k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  have he : (Real.sqrt k)^2 = k := Real.sq_sqrt (by linarith)
  have hl : 1 ≤ Real.sqrt k := by nlinarith
  have hu : 1/δ ≤ Real.sqrt k := by nlinarith
  have hx := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hu) hs.le
  have h' : Real.sqrt k ≤ δ*k := by nlinarith only [hx, congrArg (δ * ·) he]
  exact ⟨h', hl.trans h'⟩

private theorem absorb {L k δ b ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (hL : δ*k ≤ L) (h : b ≤ (L^3 + k*L^2)*ε) :
    b / (1+1/δ) ≤ L^3 * ε := by
  have h' : k ≤ L*(1/δ) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hδ, mul_comm]
    exact hL
  have t := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ L^2*ε)
  apply (div_le_iff₀ (by positivity : 0 < 1 + 1/δ)).mpr
  linarith only [h,t]

private theorem unpad {k m : ℕ} {a c ε : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hε : 0 < ε) (hm : c * (k : ℝ)^2 ≤ m)
    (hp : a * (k : ℝ)^6 ≤ ((max m (k^2) : ℕ) : ℝ)^3 * ε) :
    c^3 * a * (k : ℝ)^6 ≤ (m : ℝ)^3 * ε := by
  have hq : c * ((max m (k^2) : ℕ) : ℝ) ≤ m := by
    rw [Nat.cast_max,Nat.cast_pow,mul_max_of_nonneg _ _ hc.le]
    exact max_le (mul_le_of_le_one_left (by positivity) hc') hm
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hq 3) hε.le
  rw [mul_pow] at h
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ c^3)).trans
    (by simpa only [mul_assoc] using h)

private theorem rescale {b d m k : ℕ} {a ε : ℝ}
    (hb : 0 < b) (hk : k = d / b) (hk' : 1 ≤ k) (ha : 0 < a)
    (h : a * (k : ℝ)^6 ≤ (m : ℝ)^3 * ε) :
    a / (2 * (b : ℝ))^6 * (d : ℝ)^6 ≤ (m : ℝ)^3 * ε := by
  have hy : d < (k+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
  have hz : d ≤ k*(2*b) := by
    rw [← mul_assoc]
    exact hy.le.trans (Nat.mul_le_mul_right b (by omega))
  have h' : (d : ℝ) ≤ k * (2*(b : ℝ)) := by exact_mod_cast hz
  have hw := pow_le_pow_left₀ (by positivity) h' 6
  rw [mul_pow] at hw
  rw [div_mul_eq_mul_div]
  apply le_trans _ h
  apply (div_le_iff₀ (by positivity : 0 < (2*(b : ℝ))^6)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hw ha.le

/-- The small-dimensional term follows from the mixed response estimate.
The second input below is the fixed-accuracy estimate from the paper. -/
theorem combine
    (hmix : ∃ b : ℝ, 0 < b ∧
      ∀ {d M N : ℕ} {ε : ℝ}, 2 ≤ d → 0 < ε → ε ≤ 1/4 →
        ∀ C : SwitchCircuit (.dim d) M N, C.Simulates ε →
          b ≤ ((M + N : ℕ) : ℝ)^3 * ε)
    (hfixed : ∃ c : ℝ, 0 < c ∧ ∃ r : ℕ,
      ∀ {d M N : ℕ} {ε : ℝ}, r ≤ d → 0 < ε → ε ≤ 1/4 →
        ∀ C : SwitchCircuit (.dim d) M N, C.Simulates ε →
          c * (d : ℝ)^2 ≤ ((M + N : ℕ) : ℝ))
    (hmod : ModerateEstimate) (hprec : PrecisionEstimate) :
    UniformLower := by
  obtain ⟨b,hb,hq⟩ := hmix
  obtain ⟨c,hc,r,hf⟩ := hfixed
  obtain ⟨δ,a,hδ,ha,r₁,h₁⟩ := hmod
  obtain ⟨K,hK,g,hg,r₂,h₂⟩ := hprec
  let B := 8*K^2
  let k₀ := r₁ + r₂ + ⌈(1/δ)^2⌉₊ + 1
  let D := r + k₀*B
  let A := min ((min c 1)^3*a) (g/(1+1/δ))
  have hB : 8 ≤ B := by
    have : 1 ≤ K^2 := one_le_pow₀ hK
    unfold B
    omega
  have hBp : 0 < B := by omega
  have h₀ : 1 ≤ k₀ := by unfold k₀; omega
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨min (b/(D:ℝ)^6) (A/(2*(B:ℝ))^6),by positivity,?_⟩
  intro d M N ε hd hε hu C hs
  by_cases hd' : d < D
  · apply le_trans _ (hq hd hε hu C hs)
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (D:ℝ)^6)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd'.le) 6) hb.le
  let k := d/B
  have hk : k₀ ≤ k := (Nat.le_div_iff_mul_le hBp).mpr (by unfold D at hd'; omega)
  have hkp : 0 < k := by omega
  have hkB : B*k ≤ d := Nat.mul_div_le _ _
  have hk8 : 8*k ≤ d := (Nat.mul_le_mul_right _ hB).trans hkB
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hkp
  have hkδ : (1/δ)^2 ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(1/δ)^2⌉₊ ≤ k by unfold k₀ at hk; omega))
  obtain ⟨hL₀,hL₁⟩ := sqrt_covered hk1 hδ hkδ
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  refine rescale hBp (k := k) rfl hkp hA ?_
  by_cases hl : load (M+N) k ≤ δ*k
  · let q := max (M+N) (k^2)
    have hlq : load q k = max (load (M+N) k) 1 := by
      have hpk : 0 < (k:ℝ)^2 := by positivity
      unfold load q
      rw [Nat.cast_max, Nat.cast_pow, ← max_div_div_right hpk.le, div_self hpk.ne']
    have hsmall := h₁ (q := q) (by unfold k₀ at hk; omega) hk8 hd hε hu
      (le_max_left _ _) (by rw [hlq]; exact le_max_right _ _)
      (by rw [hlq]; exact max_le hl hL₁) C hs
    have hf' := hf (by unfold D at hd'; omega) hε hu C hs
    have ht : (k:ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
    have hc' : min c 1 * (k:ℝ)^2 ≤ ((M+N:ℕ):ℝ) :=
      (mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ (by positivity) ht 2)
        (by positivity) hc.le).trans hf'
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (unpad (lt_min hc zero_lt_one) (min_le_right _ _) hε hc' (clear_load hkp hsmall))
  · have hlarge := h₂ (q := M+N) (by unfold k₀ at hk; omega) hkB hd hε hu
      le_rfl (hL₀.trans (le_of_not_ge hl)) C hs
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (clear_load hkp (absorb hδ hε (le_of_not_ge hl) hlarge))

end QuantumSwitch.Accuracy.Optimal
