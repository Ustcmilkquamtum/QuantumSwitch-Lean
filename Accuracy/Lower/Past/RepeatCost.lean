import Accuracy.Lower.Past.Repeat
import Accuracy.Lower.Past.YoungLoss

/-!
# Averaged repeated-return loss with explicit constants
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Past

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open QuantumSwitch.Accuracy.Lower.Rare
open Function QIT Matrix
open scoped ComplexConjugate Kronecker

noncomputable section

open QuantumSwitch.Paper.Lower.Reverse (Wave)
open QuantumSwitch.Accuracy.Lower.FlagWindow (positions)

variable {k n m r : ℕ} [NeZero k] {G : Type} [Fintype G] (A B : Positions n)

private theorem repeat_scalar {q a b N u x y : ℝ} (hb : 0 ≤ b)
    (ha' : a ≤ q) (hq : q ≤ 1) (hn : b ≤ N) (hp : 0 ≤ N)
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * (264196*u + 1028*(b*y) + 2*(N*x)) ≤
      264196*q*u + 1028*N*y + 2*N*x := by
  have h₁ := mul_le_mul_of_nonneg_right ha' hu
  have h₂ := (mul_le_of_le_one_left (mul_nonneg hb hy) (ha'.trans hq)).trans
    (mul_le_mul_of_nonneg_right hn hy)
  have h₃ := mul_le_of_le_one_left (mul_nonneg hp hx) (ha'.trans hq)
  linarith only [h₁,h₂,h₃]

theorem repeat_cost (hd : Disjoint A B) (ha : A.card ≤ m) (hm : m ≤ k^2)
    (v : Wave n (Fin k) G) :
    repeatTerm A B v ≤ 264196 * ((m:ℝ)/(k:ℝ)^2) * weight v +
      1028*(n:ℝ)^2 * weight (spill B v) + 2*(n:ℝ)^2 * weight (spill A v) := by
  have hk : 0 < k := NeZero.pos k
  have hq : (m:ℝ)/(k:ℝ)^2 ≤ 1 :=
    (div_le_one (by positivity : 0 < (k:ℝ)^2)).mpr (by exact_mod_cast hm)
  have he (I : Positions n) : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hb : (B.card:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (he B).trans (by nlinarith : n ≤ n^2)
  have hab : (A.card:ℝ) * B.card ≤ (n:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul (he A) (he B)).trans_eq (sq n).symm
  have hw := repeated_sum A B hd v
  have hx := mul_le_mul_of_nonneg_right hab (weight_nonneg (spill A v))
  have hw' := hw.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)))
  exact (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ (A.card:ℝ)/(k:ℝ)^2)).trans
    (repeat_scalar (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast ha) (by positivity))
      hq hb (by positivity) (weight_nonneg _) (weight_nonneg _) (weight_nonneg _))

theorem repeat_mask (ω : Pattern n) (hm : m ≤ k^2) (v : Wave n (Fin k) G) :
    (if count ω ≤ m then repeatTerm (positions A replace ω) (positions Aᶜ replace ω) v else 0) ≤
      264196 * ((m:ℝ)/(k:ℝ)^2) * weight v +
      1028*(n:ℝ)^2 * weight (spill (positions Aᶜ replace ω) v) +
      2*(n:ℝ)^2 * weight (spill (positions A replace ω) v) := by
  split
  · rename_i hω
    exact repeat_cost _ _ (marked_disjoint A ω) ((marked_count A ω).trans hω) hm v
  · exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (weight_nonneg _))
      (mul_nonneg (by positivity) (weight_nonneg _)))
      (mul_nonneg (by positivity) (weight_nonneg _))

theorem repeat_all (E : Experiment k r n) (C : Protocol k n) (b : Bit)
    (hs : E.P.p*n ≤ m) (hm : m ≤ k^2) :
    (∑ ω : Pattern n, if count ω ≤ m then
      repeatTerm (positions A replace ω) (positions Aᶜ replace ω) (wave C ω (E.output C b))
        else 0) ≤
      264196 * ((m:ℝ)/(k:ℝ)^2) * weight (E.output C b) +
      1030*(n:ℝ)^2 * (1/2:ℝ)^k := by
  refine (Finset.sum_le_sum fun ω _ => repeat_mask A ω hm (wave C ω (E.output C b))).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,wave_weight]
  have ha := mul_le_mul_of_nonneg_left (spill_total E C A b hs hm) (sq_nonneg (n:ℝ))
  have hb := mul_le_mul_of_nonneg_left (spill_total E C Aᶜ b hs hm) (sq_nonneg (n:ℝ))
  linarith only [ha,hb]

end

end QuantumSwitch.Accuracy.Lower.Rare.Past
