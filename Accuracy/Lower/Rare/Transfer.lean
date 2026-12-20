import Accuracy.Lower.Rare.Compare

/-!
# Returning from differentiated amplitudes to the measured interference

A weighted Cauchy inequality is applied before integration. Its free
parameter also controls the width of the environmental windows.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Paper.Lower.Coherent (young)

variable {X : Type} [Fintype X] {τ : ℝ} {k n r m j : ℕ}

theorem second_weight (u v : X → ℂ) :
    weight v ≤ 2 * (weight u + weight (u-v)) := by
  have h := Frame.weight_add_le u (-(u-v))
  have hn : weight (-(u-v)) = weight (u-v) := by simp only [weight,Pi.neg_apply,norm_neg]
  rwa [← sub_eq_add_neg,sub_sub_cancel,hn] at h

theorem transfer (u v x y : X → ℂ) {B F : ℝ}
    (hu : weight u ≤ B) (hv : weight v ≤ B)
    (ht : 0 < τ) (ht' : τ ≤ 1)
    (h : (overlap x y).re ≤ 16*τ*(weight x + weight y) + F) :
    (overlap u v).re ≤ 70*τ*B + 36*τ⁻¹*(weight (u-x) + weight (v-y)) + F := by
  have h1 : (overlap u v).re - (overlap x v).re ≤
      τ/2 * weight v + τ⁻¹/2 * weight (u-x) := by
    rw [← Complex.sub_re,← overlap_sub_left]
    refine (Complex.re_le_norm _).trans ?_
    rw [Frame.overlap_flip v (u-x),RCLike.norm_conj]
    exact young v (u-x) ht
  have h2 := (Complex.re_le_norm _).trans (young x (v-y) ht)
  rw [overlap_sub_right,Complex.sub_re] at h2
  have hb := (weight_nonneg _).trans hu
  have hx := mul_le_mul_of_nonneg_left (second_weight u x) ht.le
  have hy := mul_le_mul_of_nonneg_left (second_weight v y) ht.le
  have hτ : τ ≤ τ⁻¹ := ht'.trans (one_le_inv₀ ht |>.mpr ht')
  have he := mul_le_mul_of_nonneg_right hτ (weight_nonneg (u-x))
  have hf := mul_le_mul_of_nonneg_right hτ (weight_nonneg (v-y))
  linarith only [h,h1,h2,hx,hy,he,hf,mul_nonneg ht.le hb,
    mul_le_mul_of_nonneg_left hu ht.le,mul_le_mul_of_nonneg_left hv ht.le,
    mul_nonneg ht.le (weight_nonneg (u-x)),mul_nonneg ht.le (weight_nonneg (v-y))]

def expenseCost (m : ℕ) (P η : Probability) (τ ε : ℝ) : ℝ :=
  ((4:ℝ)⁻¹)^m + 4*ε + 2*η.p*P.p^2 + 140*τ*P.p^2

theorem expenseCost_nonneg {P η : Probability} {ε : ℝ} (ht : 0 < τ) (he : 0 ≤ ε) :
    0 ≤ expenseCost m P η τ ε := by
  have h := η.nonneg
  unfold expenseCost
  positivity

namespace Experiment

variable [NeZero k] [NeZero r] (G : Experiment k r n) (C : Protocol k n)

def error (m : ℕ) (b : Bit) : ℝ :=
  weight (G.projected C m b - G.extracted C m b)

theorem pointwise {ε : ℝ} (h : Simulates C G.D ε) (he : ε ≤ G.P.p^4)
    (hη : 0 < G.N.η.p) (hm : 0 < m) (hn : 16*n*G.P.p ≤ m) (hj : (j:ℝ)/r ≤ τ)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) :
    G.magnitude^2 * G.cross.re ≤ G.expense * expenseCost m G.P G.N.η τ ε +
      36*τ⁻¹*(G.error C m 1 + G.error C m 0) +
      reverseCost G.N.η τ * (G.reversed C 1 m + G.reversed C 0 m) +
      residualCost n r G.N.η * ((n:ℝ)^2 * ∑ ω, G.losses C j ω) := by
  have hu : τ ≤ 1 := by linarith
  have hc := G.compare C hη m (hj.trans ht') ht hu
  have hs : spread j r τ ≤ 16*τ := by unfold spread; linarith
  have hl := mul_le_mul_of_nonneg_right hs (add_nonneg
    (weight_nonneg (G.extracted C m 1)) (weight_nonneg (G.extracted C m 0)))
  rw [add_assoc] at hc
  have hx := transfer _ _ _ _ (G.projected_le h he m 1) (G.projected_le h he m 0)
    ht hu (hc.trans (add_le_add hl le_rfl))
  have hm' := G.interference h hm hn
  unfold error expenseCost
  linarith only [hx,hm']

end Experiment
end QuantumSwitch.Accuracy.Lower.Rare
