import Accuracy.Lower.Rare.Result
import Accuracy.TwoSidedCorrection.Theorem
import Accuracy.OneQuery

/-!
# Draft 2, Corollary S6.1, the finite minima

The targets have dimension at least two. The real-valued query counts
are used only together with proofs that the corresponding extended
natural minima are finite.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Separation

abbrev Dimension := {d : ℕ // 2 ≤ d}

instance : Nonempty Dimension := ⟨⟨2,le_rfl⟩⟩
instance (d : Dimension) : NeZero d.val := ⟨by have := d.property; omega⟩

abbrev target (d : Dimension) := Register.dim d.val

theorem card (d : Dimension) : Fintype.card (target d) = d.val := Fintype.card_fin _

theorem dim_pos (d : Dimension) : 0 < (d.val : ℝ) := by
  have hd : 0 < d.val := by have := d.property; omega
  exact_mod_cast hd

def sw (d : Dimension) (ε : ℝ) : ℝ := (Q (target d) ε).toNat
def one (d : Dimension) (ε : ℝ) : ℝ := (Qone (target d) ε).toNat
def dil (d : Dimension) (ε : ℝ) : ℝ := (D (target d) ε).toNat

/-- Equation (finald), including finiteness. -/
theorem dilation_bounds :
    ∃ b : ℝ, 0 < b ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      D (target d) ε ≠ ⊤ ∧ Qone (target d) ε ≠ ⊤ ∧
      b * (d.val : ℝ)^2 / Real.sqrt ε ≤ dil d ε ∧
      dil d ε ≤ (Real.pi+2) * (d.val : ℝ)^2 / Real.sqrt ε ∧
      b * (d.val : ℝ)^2 / Real.sqrt ε ≤ one d ε ∧
      one d ε ≤ (Real.pi+2) * (d.val : ℝ)^2 / Real.sqrt ε := by
  obtain ⟨b,hb,h⟩ := OneQuery.uniform
  refine ⟨b,hb,?_⟩
  intro d ε hε hu
  have hs := h (target d) (by rw [card]; exact d.property) ε hε hu
  rw [card] at hs
  obtain ⟨m,n,hm,hn,h₁,h₂,h₃,h₄⟩ := hs
  simp only [dil,one,hm,hn,ENat.toNat_natCast]
  simp only [Nat.cast_add (R := ℝ),Nat.cast_one]
  exact ⟨by simp,by simp,h₂,h₄,h₁.trans (le_add_of_nonneg_right zero_le_one),h₃⟩

open TwoSided

theorem lower_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      ∀ q : ℕ, Q (target d) ε = q →
        c * max ((d.val : ℝ)^2 / ε^(1/4 : ℝ)) ((d.val : ℝ)^(4/3 : ℝ) / ε^(1/3 : ℝ))
          ≤ (q : ℝ) := by
  obtain ⟨a,ha,hf⟩ := Lower.Frame.frame_cost
  obtain ⟨b,hb,hr⟩ := Lower.Rare.rare_cost
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro d ε hε hu q hq
  have h₁ := Nat.ceil_le.mp (ENat.natCast_le_natCast.mp
    ((hf d.val d.property ε hε hu).trans_eq hq))
  have h₂ := Nat.ceil_le.mp (ENat.natCast_le_natCast.mp
    ((hr d.val d.property ε hε hu).trans_eq hq))
  rw [show (-1/3 : ℝ) = -(1/3) by norm_num, Real.rpow_neg hε.le, ← div_eq_mul_inv] at h₁
  rw [show (-1/4 : ℝ) = -(1/4) by norm_num, Real.rpow_neg hε.le, mul_assoc,
    ← div_eq_mul_inv] at h₂
  rw [mul_max_of_nonneg _ _ (le_min ha.le hb.le)]
  exact max_le ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h₂)
    ((mul_le_mul (min_le_left _ _) (le_max_right _ _) (by positivity) ha.le).trans h₁)

/-- Equation (finalq). A common constant works for both lower bounds. -/
theorem switch_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ d : Dimension, ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      Q (target d) ε ≠ ⊤ ∧
      c * max ((d.val : ℝ)^2 / ε^(1/4 : ℝ)) ((d.val : ℝ)^(4/3 : ℝ) / ε^(1/3 : ℝ))
        ≤ sw d ε ∧
      sw d ε ≤ uniformConstant * (d.val : ℝ)^2 / ε^(1/3 : ℝ) := by
  obtain ⟨c,hc,h⟩ := lower_bounds
  refine ⟨c,hc,?_⟩
  intro d ε hε hu
  obtain ⟨q,hq,hb⟩ := Q_bound (target d) (by rw [card]; exact d.property) hε hu
  rw [card] at hb
  simp only [sw,hq,ENat.toNat_natCast]
  exact ⟨by simp,h d ε hε hu q hq,hb⟩

end QuantumSwitch.Accuracy.Separation
