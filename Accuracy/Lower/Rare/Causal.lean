import Accuracy.Lower.Rare.Expectation

/-!
# Inclusion and exclusion for private tests

First evaluate a fixed test on the full output of the simulator. Only
then select the visible component on which both bits have flipped.
The sector comparison is applied four times, independently of the number
of physical calls.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Rare

open Matrix QIT
open QuantumSwitch.Accuracy.Lower.Frame (Pair weight_scale)

def subsets (S : Mask) := Finset.univ.filter (allows S)

theorem valid_map (b : Bit) (S : Mask) :
    valid b S = (subsets S).map
      (⟨fun J => (b,S,J),fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩ : Mask ↪ Address) := by
  ext ⟨d,T,J⟩
  rw [valid_iff,Finset.mem_map]
  constructor
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨J,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  · rintro ⟨K,h,e⟩
    change (b,S,K) = (d,T,J) at e
    obtain ⟨rfl,rfl,rfl⟩ := (show b = d ∧ S = T ∧ K = J by simpa using e)
    exact ⟨rfl,rfl,(Finset.mem_filter.mp h).2⟩

def prediction (P : Probability) (r : Mask → ℝ) (S : Mask) :=
  ∑ J ∈ subsets S, P.attenuation S J ^ 2 * r J

theorem mask_sum (f : Mask → ℝ) :
    (∑ J, f J) = f both + f onlyA + (f onlyB + f neither) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  rfl

theorem prediction_identity (P : Probability) (r : Mask → ℝ) :
    r both = prediction P r both -
      P.a^2 * (prediction P r onlyA + prediction P r onlyB) +
      P.a^4 * prediction P r neither := by
  simp only [prediction,subsets,Finset.sum_filter,mask_sum]
  simp [allows,both,onlyA,onlyB,neither,Probability.attenuation]
  ring

private theorem inversion (P : Probability) (r : Mask → ℝ) (δ : ℝ)
    (h : ∀ S, |prediction P r S| ≤ δ) :
    |r both| ≤ 4*δ := by
  have ha (m : ℕ) (x : ℝ) : |P.a^m*x| ≤ |x| := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg P.a_nonneg m)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ P.a_nonneg P.a_le)
  rw [prediction_identity P r]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) (ha 4 _)).trans ?_
  have he := (ha 2 (prediction P r onlyA + prediction P r onlyB)).trans (abs_add_le _ _)
  linarith only [he,h both,h onlyA,h onlyB,h neither]

variable {k : ℕ} [NeZero k] {E F H : Type} [Fintype E] [Fintype F] [Fintype H]
  {K : H → CMatrix (View k)} {A : Branches k E} {B : Branches k F}
  {P : Probability} {ε : ℝ}

namespace Close

theorem prediction_error (h : Close K (ideal A B P) ε) (b : Bit) (S : Mask)
    (T : Test (H × Pair k)) :
    |(∑ d ∈ valid b S, T.value (piece K b S d)) -
      prediction P (fun J => T.value (sectorVec K b J J)) S| ≤
        32 * Real.sqrt ε := by
  rw [valid_map,Finset.sum_map,prediction,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _J ∈ subsets S, 8 * Real.sqrt ε := by
      refine Finset.sum_le_sum fun J hJ => ?_
      have hj := h.sector_error b (Finset.mem_filter.mp hJ).2
      have hx : weight (sectorVec K b S J) ≤ 1 := h.piece_bound b S _
      have hy : weight (sectorVec K b J J) ≤ 1 := h.piece_bound b J _
      have hz : weight ((P.attenuation S J : ℂ) • sectorVec K b J J) ≤ 1 := by
        rw [weight_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs]
        exact (mul_le_of_le_one_left (weight_nonneg _)
          (pow_le_one₀ (P.attenuation_range S J).1 (P.attenuation_range S J).2)).trans hy
      rw [← T.scale]
      refine (T.vary _ _ hx hz).trans ?_
      have hu := Real.sqrt_le_sqrt hj
      rw [Real.sqrt_mul (by norm_num)] at hu
      have ht : Real.sqrt 4 = 2 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4),Real.sqrt_nonneg 4]
      rw [ht] at hu
      linarith only [hu]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have ht : (subsets S).card ≤ 4 := (Finset.card_le_univ _).trans (by simp [Mask])
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : ((subsets S).card:ℝ) ≤ 4)
        (by positivity : 0 ≤ 8 * Real.sqrt ε)).trans_eq (by ring)

theorem causal (h : Close K (ideal A B P) ε) (b : Bit)
    (T : Test (H × Pair k)) (hfull : ∀ S, ∑ d, T.value (piece K b S d) = 0)
    (hε : 0 ≤ ε) (he : ε ≤ 1) :
    |T.value (selected K b)| ≤ 136 * Real.sqrt ε := by
  let r := fun J => T.value (sectorVec K b J J)
  have hc (S : Mask) : |prediction P r S| ≤ 34 * Real.sqrt ε := by
    have hu : |∑ d ∈ (valid b S)ᶜ, T.value (piece K b S d)| ≤ 2 * ε := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun d _ => T.bound (piece K b S d))).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h.invalid_error b S) (by norm_num)
    have ht := hfull S
    rw [← Finset.sum_add_sum_compl (valid b S)] at ht
    have hw := h.prediction_error b S T
    change |(∑ d ∈ valid b S, T.value (piece K b S d)) - prediction P r S| ≤ _ at hw
    have hle : ε ≤ Real.sqrt ε := by
      nlinarith only [hε,Real.sqrt_nonneg ε,Real.sq_sqrt hε,mul_le_mul_of_nonneg_left he hε]
    rw [abs_le] at hu hw ⊢
    constructor <;> linarith only [hu,hw,ht,hle]
  exact (inversion P r _ hc).trans_eq (by ring)

end Close
end QuantumSwitch.Accuracy.Lower.Rare
