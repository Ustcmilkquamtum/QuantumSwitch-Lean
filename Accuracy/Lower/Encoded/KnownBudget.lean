import Accuracy.Lower.Encoded.Result

/-!
# The final budget comparison for a known activation probability

For every fixed positive lower bound on q/q₀ the program size can be
chosen before k, q and q₀. The exponential remainder is then absorbed
in the fourth power of the known activation probability.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Filter Topology QIT

variable {γ b c : ℝ} {P : Probability} {k q q₀ : ℕ}

private theorem eventually_scaled (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, 16 ≤ b * (k:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ⌈16/b⌉₊] with k hk hn
  have h : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [mul_comm,← div_le_iff₀ hb]
  exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr hn).trans (le_self_pow₀ h (by decide)))

private theorem budget_le (hγ : 0 < γ) (hb : 0 < b) (hP : 0 < P.p)
    (hk : 16 ≤ b * (k:ℝ)^2) (ht : 16 ≤ γ*b * (k:ℝ)^2)
    (hq : k^2 ≤ q₀) (hu : b*q₀ ≤ q) (hp : P.p*q₀ = γ*(k:ℝ)^2) :
    2 * ⌈2 * (⌈γ*b/16*(k:ℝ)^2⌉₊:ℝ) / P.p⌉₊ + 2 ≤ q := by
  let m := ⌈γ*b/16*(k:ℝ)^2⌉₊
  have hl : (k:ℝ)^2 ≤ q₀ := by exact_mod_cast hq
  have ha : 16 ≤ b * q₀ := hk.trans (mul_le_mul_of_nonneg_left hl hb.le)
  have hm : (m:ℝ) < γ*b/16 * (k:ℝ)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : 4 * (m:ℝ) / P.p ≤ b * q₀ / 2 := by
    rw [div_le_iff₀ hP]
    linarith only [hm,ht,congrArg (b * ·) hp]
  have hn := Nat.ceil_lt_add_one (show 0 ≤ 2*(m:ℝ)/P.p by positivity)
  have hx : 2 * (⌈2*(m:ℝ)/P.p⌉₊ : ℝ) + 2 ≤ q := by
    have eq : 4 * (m:ℝ) / P.p = 2 * (2 * (m:ℝ) / P.p) := by ring
    linarith only [he,hn,ha,hu,eq]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact hx

private theorem exponential_absorbed (hγ : 0 < γ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)^8 * Real.exp (-c*k) ≤ γ^4 := by
  have hh := tendsto_pow_const_mul_const_pow_of_lt_one 8
    (Real.exp_pos (-c)).le (Real.exp_lt_one_iff.mpr (by linarith))
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < γ^4 by positivity))] with k hk
  rw [mul_comm (-c),Real.exp_nat_mul]
  exact hk.le

private theorem power_absorbs (hγ : 0 < γ) (hk : 1 ≤ k) (hq : q₀ ≤ k^4)
    (he : (k:ℝ)^8 * Real.exp (-c*k) ≤ γ^4) (hp : P.p*q₀ = γ*(k:ℝ)^2) :
    Real.exp (-c*k) ≤ P.p^4 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq' : (q₀:ℝ) ≤ (k:ℝ)^4 := by exact_mod_cast hq
  have hu : γ ≤ P.p * (k:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)^2 by positivity)
    rw [← hp,mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left hq' P.nonneg
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^8 by positivity)
  exact he.trans ((pow_le_pow_left₀ hγ.le hu 4).trans_eq (by ring))

set_option synthInstance.maxSize 4096

theorem known_budget (hγ : 0 < γ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
      ∀ [NeZero k] (q q₀ : ℕ), k^2 ≤ q₀ → q₀ ≤ k^4 → b*q₀ ≤ q →
      ∀ (P : Probability), 0 < P.p → P.p*q₀ = γ*(k:ℝ)^2 → ∀ (T : Register)
      (V : ReferenceIsometry (Code k) T) (σ : State (Code k)),
      ∃ M N : ℕ, M + N ≤ q ∧ ∃ d : SwitchCircuit T M N, ∀ A B : Active k,
        CompleteBound (d.output (reset V σ (oracle P 0 A)) (reset V σ (oracle P 1 B)))
          (qSwitch (reset V σ (oracle P 0 A)) (reset V σ (oracle P 1 B))) (C*P.p^4) := by
  obtain ⟨C,c,hC,hc,H⟩ := encoded_family (γ*b/16) (by positivity)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_scaled hb,eventually_scaled (mul_pos hγ hb),
    exponential_absorbed hγ hc] with k hk hs ht he
  intro _ q q₀ hq hq' hu P hP hp T V σ
  obtain ⟨M,N,hn,d,hd⟩ := H k P hP T V σ
  refine ⟨M,N,hn.trans (budget_le hγ hb hP hs ht hq hu hp),d,fun A B => (hd A B).mono ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (power_absorbs hγ hk hq' he hp) hC.le]

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
