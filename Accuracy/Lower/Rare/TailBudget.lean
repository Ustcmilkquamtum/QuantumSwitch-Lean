import Accuracy.Lower.Rare.Decay
import Accuracy.Lower.Rare.Contradiction

/-! # Uniform truncation bounds over budgets up to k⁴ -/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

variable {k n r m j : ℕ} {P : Probability} {γ θ : ℝ}

theorem tails_of_decay (hk : 1 ≤ (k:ℝ)) (hr : 1 ≤ (r:ℝ)) (hn : (n:ℝ) ≤ 2*(k:ℝ)^4)
    (hg : 0 < γ) (hp : γ ≤ P.p*k^2) (ht : 2*θ ≤ 1) (hm : 2*θ*k ≤ m) (hj : 2*θ*k ≤ j)
    (hd : 10^10 * (k:ℝ)^20 * decay θ k ≤ slack * γ^2) :
    Tails k n r m j P := by
  have hk' : 0 < (k:ℝ) := by linarith
  have hs := slack_pos
  have h : 10^10 * (k:ℝ)^16 * decay θ k ≤ slack * P.p^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)^4 by positivity)
    calc
      _ = 10^10 * (k:ℝ)^20 * decay θ k := by ring
      _ ≤ slack * γ^2 := hd
      _ ≤ slack * (P.p*k^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hp 2) hs.le
      _ = _ := by ring
  have hz := decay_pos θ k
  have h₁ : 1 ≤ (k:ℝ)^16 := one_le_pow₀ hk
  have h₂ : (k:ℝ)^8 ≤ (k:ℝ)^16 := pow_le_pow_right₀ hk (by decide)
  have h₃ : (n:ℝ)^2 ≤ 4*(k:ℝ)^8 := by
    simpa only [show (2*(k:ℝ)^4)^2 = 4*(k:ℝ)^8 by ring] using
      pow_le_pow_left₀ (by positivity) hn 2
  have h₄ : (1+(n:ℝ)/r)^2 ≤ 9*(k:ℝ)^8 := by
    have hr' := div_le_self (Nat.cast_nonneg (α := ℝ) n) hr
    have h' : 1+(n:ℝ)/r ≤ 3*(k:ℝ)^4 := by linarith only [hr',hn,one_le_pow₀ hk (n := 4)]
    exact (pow_le_pow_left₀ (by positivity) h' 2).trans_eq (by ring)
  have h₅ : Real.exp (-(k:ℝ)) ≤ decay θ k := by
    rw [decay,Real.exp_le_exp]
    exact neg_le_neg (mul_le_of_le_one_left hk'.le (by linarith only [ht]))
  have h₆ : lostTerm k j ≤ 10^6 * decay θ k := by
    unfold lostTerm rowCap
    linarith only [h₅,decay_geometric hj,hz]
  refine ⟨?_,?_,?_⟩
  · refine (pow_le_pow_left₀ (by norm_num) (show (4:ℝ)⁻¹ ≤ 1/2 by norm_num) m).trans
      ((decay_geometric hm).trans (le_trans ?_ h))
    exact le_mul_of_one_le_left hz.le (by linarith only [h₁])
  · have h' : 2*θ*k ≤ (k:ℝ) := mul_le_of_le_one_left hk'.le ht
    exact (mul_le_mul (h₃.trans (by linarith only [h₂,h₁] :
        4*(k:ℝ)^8 ≤ 10^10*(k:ℝ)^16)) (decay_geometric h') (by positivity)
          (by positivity)).trans h
  · have hl : 0 ≤ lostTerm k j := by unfold lostTerm rowCap; positivity
    refine (mul_le_mul h₄ (mul_le_mul h₃ h₆ hl (by positivity)) (by positivity)
      (by positivity)).trans (le_trans ?_ h)
    calc
      _ = 36*10^6 * (k:ℝ)^16 * decay θ k := by ring
      _ ≤ _ := by gcongr; norm_num

end QuantumSwitch.Accuracy.Lower.Rare
