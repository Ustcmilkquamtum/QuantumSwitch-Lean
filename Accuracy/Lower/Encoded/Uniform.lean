import Accuracy.Lower.Encoded.CodeCircuit
import Accuracy.Lower.Encoded.Program.Decoder
import QuantumSwitch.Channels.Diamond

/-!
# The uniform fourth-order error on the code

The constants are chosen before the dimension, activation probability,
and both unknown active channels. A large activation probability is
covered by the distance bound for arbitrary channels.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open Matrix QIT

set_option synthInstance.maxSize 4096

def size (α : ℝ) (k : ℕ) := ⌈α*(k:ℝ)^2⌉₊

def calls (α : ℝ) (k : ℕ) (P : Probability) := attempts P (size α k) + 1

theorem calls_eq (α : ℝ) (k : ℕ) (P : Probability) :
    calls α k P + calls α k P = 2 * ⌈2 * (size α k:ℝ) / P.p⌉₊ + 2 := by
  unfold calls attempts
  omega

private theorem decay_bound {α : ℝ} (ha : 0 < α) (c : ℝ) (k : ℕ) [NeZero k] :
    Real.exp (-(size α k:ℝ)/8) ≤ Real.exp (-min c (α/8) * (k:ℝ)) := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (NeZero.pos k)
  have hu := (mul_le_mul_of_nonneg_left (le_self_pow₀ hk (by decide : (2:ℕ) ≠ 0)) ha.le).trans
    (show α * (k:ℝ)^2 ≤ size α k from Nat.le_ceil _)
  rw [Real.exp_le_exp]
  linarith only [hu,mul_le_mul_of_nonneg_right (min_le_right c (α/8))
    (Nat.cast_nonneg (α := ℝ) k)]

private theorem sum_errors {u v w x C D : ℝ}
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hv : v ≤ x) (hw : w ≤ 4*u + x) :
    2*v + C*w ≤ (2 + 4*C + D)*(u+x) := by
  linarith only [hv,mul_le_mul_of_nonneg_left hw hc,hu,mul_nonneg hc hx,
    mul_nonneg hd (add_nonneg hu hx)]

private theorem large_probability {p t C z : ℝ} (ht : 0 < t)
    (hp : t ≤ p) (hc : 0 < C) (hz : 0 ≤ z) :
    1 ≤ (2 + 4*C + (t^4)⁻¹)*(p^4+z) := by
  calc
    _ = (t^4)⁻¹ * t^4 := (inv_mul_cancel₀ (by positivity)).symm
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity))
      ((pow_le_pow_left₀ ht.le hp 4).trans (le_add_of_nonneg_right hz))
      (by positivity) (by positivity)

theorem code_uniform (α : ℝ) (ha : 0 < α) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (k : ℕ) [NeZero k] (P : Probability), 0 < P.p →
      ∃ d : SwitchCircuit (Wire k) (calls α k P) (calls α k P),
        OnCode P d (C * (P.p^4 + Real.exp (-c*(k:ℝ)))) := by
  obtain ⟨C,c,t,hC,hc,ht,H⟩ := decoder α ha
  let u := min (1/4:ℝ) (t/2)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨2 + 4*C + (u^4)⁻¹,min c (α/8),by positivity,by positivity,?_⟩
  intro k _ P hp
  by_cases h : P.p ≤ u
  · have h₁ : P.p ≤ 1/4 := h.trans (min_le_left _ _)
    have h₂ : P.p ≤ t/2 := h.trans (min_le_right _ _)
    have h₃ : (conditional P h₁).p ≤ 2*P.p^2 := small_conditional h₁
    have h₄ : (conditional P h₁).p ≤ t := by nlinarith only [hp,h₁,h₂,h₃]
    obtain ⟨read,hr⟩ := H k (conditional P h₁) h₄
    obtain ⟨d,hd⟩ := code_circuit hp h₁ read (by positivity) hr
    refine ⟨d,fun A B => (hd A B).mono ?_⟩
    apply sum_errors (by positivity) (by positivity) hC.le (by positivity) (decay_bound ha c k)
    refine add_le_add ?_ (Real.exp_le_exp.mpr ?_)
    · exact (pow_le_pow_left₀ (conditional P h₁).nonneg h₃ 2).trans_eq (by ring)
    · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity)
  · let z : Code k := ((neither,neither),0)
    obtain ⟨d,_⟩ := pad (Live k) (Finset.univ : Finset (Slots (calls α k P) (calls α k P))) z
    refine ⟨d,?_⟩
    intro A B R _ _ ρ
    exact (state_distance_le_one _ _).trans (large_probability hu (le_of_not_ge h) hC
      (Real.exp_pos _).le)

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
