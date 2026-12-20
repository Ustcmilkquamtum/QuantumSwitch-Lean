import Accuracy.Lower.Rare.Budget
import Accuracy.Lower.Frame.FrameBridge

/-!
# Rare activations in all dimensions and query ranges

The padded schedule is used only in the range between k² and k⁴.
In the other ranges the frame theorem supplies the required estimate.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

def QuarticResult : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 →
    ∀ {M N : ℕ} (C : SwitchCircuit (.dim d) M N), C.Simulates ε →
      c * (d : ℝ)^8 ≤ ((M+N : ℕ) : ℝ)^4 * ε

def PowerResult : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1/4 →
    ∀ {M N : ℕ} (C : SwitchCircuit (.dim d) M N), C.Simulates ε →
      c * (d : ℝ)^2 * ε^(-1/4 : ℝ) ≤ ((M+N : ℕ) : ℝ)

private theorem from_frame {c d q ε b : ℝ} (hc : 0 < c) (hb : 0 < b) (hq : 0 ≤ q)
    (h : c*d^4 ≤ q^3*ε) (hd : d^4 ≤ b^4 * q) :
    c/b^4 * d^8 ≤ q^4*ε := by
  calc
    _ = c/b^4 * d^4 * d^4 := by ring
    _ ≤ c/b^4 * d^4 * (b^4 * q) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = c*d^4*q := by field_simp
    _ ≤ q^3*ε*q := mul_le_mul_of_nonneg_right h hq
    _ = _ := by ring

private theorem from_medium {c a d k q ε : ℝ} (hc : 0 < c) (ha : 0 < a)
    (he : 0 < ε) (hd : 0 ≤ d) (hk : k ≤ d) (hk' : 0 ≤ k) (hs : d ≤ 32*k)
    (hq : c*d^2 ≤ q) (h : a*k^8 ≤ (max q (k^2))^4 * ε) :
    (min 1 c)^4 * a / 32^8 * d^8 ≤ q^4 * ε := by
  have hq' : 0 ≤ q := (mul_nonneg hc.le (sq_nonneg _)).trans hq
  have hc' : 0 < min 1 c := lt_min zero_lt_one hc
  have hp : min 1 c * max q (k^2) ≤ q := by
    rw [mul_max_of_nonneg _ _ hc'.le]
    refine max_le (mul_le_of_le_one_left hq' (min_le_left _ _)) (le_trans ?_ hq)
    exact mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hk' hk 2) (sq_nonneg _) hc.le
  calc
    _ ≤ (min 1 c)^4 * a / 32^8 * (32*k)^8 := by gcongr
    _ = (min 1 c)^4 * (a*k^8) := by ring
    _ ≤ (min 1 c)^4 * ((max q (k^2))^4 * ε) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (min 1 c * max q (k^2))^4 * ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 4) he.le

theorem quartic_of_cubic (h : Frame.CubicResult) : QuarticResult := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨a,ha,K,hK,H⟩ := medium_budget
  have hK' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  let b := 32*(K:ℝ)
  have hb : 0 < b := by unfold b; positivity
  let u := min (c/b^4) ((min 1 c)^4 * a / 32^8)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u,hu,?_⟩
  intro d hd ε hε he M N C hs
  obtain ⟨hq,hc'⟩ := h d hd ε hε he C hs
  let q := M+N
  let k := d/16
  have hq' : 0 < (q:ℝ) := lt_of_lt_of_le (by positivity) hq
  have hq₁ : 1 ≤ (q:ℝ) := by
    have : 0 < q := by exact_mod_cast hq'
    exact_mod_cast (show 1 ≤ q by omega)
  have easy (hdq : (d:ℝ)^4 ≤ b^4*q) : u*(d:ℝ)^8 ≤ (q:ℝ)^4*ε :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (from_frame hc hb hq'.le hc' hdq)
  by_cases ht : d ≤ 32*K
  · apply easy
    have hdb : (d:ℝ) ≤ b := by unfold b; exact_mod_cast ht
    exact (pow_le_pow_left₀ (by positivity) hdb 4).trans
      (le_mul_of_one_le_right (by positivity) hq₁)
  have hkk : K ≤ k := by unfold k; omega
  have hk : 0 < k := by omega
  have : NeZero k := ⟨hk.ne'⟩
  have hdk : 16*k ≤ d := by unfold k; omega
  have hkd : (k:ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
  have hkd' : (d:ℝ) ≤ 32*k := by exact_mod_cast (show d ≤ 32*k by unfold k; omega)
  by_cases hh : q ≤ k^4
  · have hhigh : max q (k^2) ≤ k^4 :=
      max_le hh (Nat.pow_le_pow_right hk (by decide))
    obtain ⟨E,hE⟩ := protocol hdk hs (le_max_left q (k^2))
    have hn := H hkk (le_max_right _ _) hhigh hE hε.le
    rw [Nat.cast_max,Nat.cast_pow] at hn
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (from_medium hc ha hε (by positivity) hkd (by positivity) hkd' hq hn)
  · apply easy
    have hbb : (32:ℝ) ≤ b := le_mul_of_one_le_right (by norm_num) (by exact_mod_cast hK)
    have hqk : (k:ℝ)^4 ≤ q := by exact_mod_cast (le_of_not_ge hh)
    calc
      _ ≤ (32*(k:ℝ))^4 := pow_le_pow_left₀ (by positivity) hkd' 4
      _ = (32:ℝ)^4 * (k:ℝ)^4 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) hbb 4) hqk
        (by positivity) (by positivity)

theorem QuarticResult.power (h : QuarticResult) : PowerResult := by
  obtain ⟨c,hc,h⟩ := h
  have hc' : 0 < min 1 c := lt_min zero_lt_one hc
  have hh : min 1 c ^ 4 ≤ c := (pow_le_of_le_one hc'.le (min_le_left _ _)
    (by decide : (4:ℕ) ≠ 0)).trans (min_le_right _ _)
  refine ⟨min 1 c,hc',?_⟩
  intro d hd ε hε he M N C hs
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,← pow_mul,← Real.rpow_mul_natCast hε.le,
    show (-1/4:ℝ) * (↑(4:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg hε.le,Real.rpow_one,
    ← div_eq_mul_inv]
  exact (div_le_iff₀ hε).mpr ((mul_le_mul_of_nonneg_right hh (by positivity)).trans
    (h d hd ε hε he C hs))

end QuantumSwitch.Accuracy.Lower.Rare
