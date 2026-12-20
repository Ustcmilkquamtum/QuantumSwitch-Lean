import Paper.Lower.Reverse.Branches
import Paper.Lower.Reverse.Double
import Paper.Lower.Reverse.Preparation

/-!
# Lemma S3.9. The reverse-order Bell tests on a purified chronological comb
-/

namespace QuantumSwitch.Paper.Lower.Reverse

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} (A B : Finset (Fin n))

private theorem sum_branches (δ : ℝ) (f : Fin n → Fin n → ℝ)
    (g : Fin n → ℝ) (u : Fin n → Fin n → Fin n → ℝ) (hδ : 0 ≤ δ)
    (hg : ∀ j, 0 ≤ g j) (hu : ∀ j p t, 0 ≤ u j p t)
    (h : ∀ p ∈ A, ∀ t ∈ B, t < p →
      f p t ≤ 2 * (δ * g p + (A.card : ℝ) * δ * ∑ j ∈ A, u j p t)) :
    ∑ p ∈ A, ∑ t ∈ B.filter (· < p), f p t ≤
      2 * ((B.card : ℝ) * δ * (∑ p ∈ A, g p) +
       (A.card : ℝ) * δ * ∑ j ∈ A, ∑ p ∈ A, ∑ t ∈ B, u j p t) := by
  have he : ∑ p ∈ A, ∑ t ∈ B, ∑ j ∈ A, u j p t =
      ∑ j ∈ A, ∑ p ∈ A, ∑ t ∈ B, u j p t := by
    rw [Finset.sum_comm (s := A) (t := A)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  calc
    _ ≤ ∑ p ∈ A, ∑ t ∈ B, 2 * (δ * g p + (A.card : ℝ) * δ * ∑ j ∈ A, u j p t) := by
      refine Finset.sum_le_sum fun p hp => ?_
      refine (Finset.sum_le_sum (fun t ht =>
        h p hp t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2)).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro t _ _
      exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hδ (hg p))
        (mul_nonneg (mul_nonneg (by positivity) hδ) (Finset.sum_nonneg fun j _ => hu j p t)))
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [he]
      ring

variable {T X L : Register} [Nonempty T] (c : Comb T X (L.tensor T) n)
  {b : Base T (T × T) n} {v : History c}

/-- A homogeneous version, retaining the norm factor. Neither the number of
unused slots nor the total number of slots is restricted. -/
theorem reverse_weight (hd : Disjoint A B)
    (ha : A.card ≤ Fintype.card T ^ 2) (hb : B.card ≤ Fintype.card T ^ 2)
    (he : ∀ i ∈ A ∪ B, b.family i = replaced T) (hv : v ∈ sector c T (b.before 0)) :
    ∑ p ∈ A, ∑ t ∈ B.filter (· < p), weight (test c p t v) ≤
      9000 * ((A.card : ℝ) + B.card) / (Fintype.card T : ℝ)^2 * weight v := by
  let w := pack c v
  have hw : w ∈ slice c (b.before 0) := pack_mem hv
  let δ := (Fintype.card T : ℝ)⁻¹ ^ 2
  have hδ : 0 ≤ δ := sq_nonneg _
  have hp : ∀ p ∈ A, ∀ t ∈ B, t < p →
      weight (test c p t v) ≤ 2 * (δ * weight (first A P w p) +
      (A.card : ℝ) * δ * ∑ j ∈ A, weight (Q p t (R t (first A P w j)))) := by
    intro p h₁ t h₂ htp
    rw [test_weight]
    exact pair_bound A (he p (Finset.mem_union_left _ h₁)) hw
      (Finset.disjoint_left.mp hd.symm h₂) htp
  refine (sum_branches A B δ _ _ _ hδ (fun _ => weight_nonneg _)
    (fun _ _ _ => weight_nonneg _) hp).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (first_sum A P P_proj w)
    (show 0 ≤ (B.card : ℝ) * δ by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (selected_QR A B hd ha hb he hw)
    (show 0 ≤ (A.card : ℝ) * δ by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have h₃ : 0 ≤ (B.card : ℝ) * δ * weight w := by
    exact mul_nonneg (by positivity) (weight_nonneg _)
  have h₄ : 0 ≤ (A.card : ℝ) * δ * weight w := by
    exact mul_nonneg (by positivity) (weight_nonneg _)
  rw [show weight v = weight w from (pack_weight c v).symm, div_eq_mul_inv, ← inv_pow]
  change _ ≤ 9000 * ((A.card : ℝ) + B.card) * δ * weight w
  linarith only [h₃,h₄]

/-- P.S3.9 for a normalized deterministic circuit. -/
theorem reverse (hd : Disjoint A B)
    (ha : A.card ≤ Fintype.card T ^ 2) (hb : B.card ≤ Fintype.card T ^ 2)
    (he : ∀ i ∈ A ∪ B, b.family i = replaced T) (hv : v ∈ sector c T (b.before 0))
    (h1 : weight v = 1) :
    ∑ p ∈ A, ∑ t ∈ B.filter (· < p), weight (test c p t v) ≤
      9000 * ((A.card : ℝ) + B.card) / (Fintype.card T : ℝ)^2 := by
  simpa only [h1, mul_one] using reverse_weight A B c hd ha hb he hv

/-- The same bound at a fixed control value. -/
theorem reverse_control (l : L) (hd : Disjoint A B)
    (ha : A.card ≤ Fintype.card T ^ 2) (hb : B.card ≤ Fintype.card T ^ 2)
    (he : ∀ i ∈ A ∪ B, b.family i = replaced T) (hv : v ∈ sector c T (b.before 0))
    (h1 : weight v = 1) :
    ∑ p ∈ A, ∑ t ∈ B.filter (· < p), weight (control c l (test c p t v)) ≤
      9000 * ((A.card : ℝ) + B.card) / (Fintype.card T : ℝ)^2 := by
  refine le_trans ?_ (reverse A B c hd ha hb he hv h1)
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => control_weight c l _

/-- Instantiation with any normalized pure input, including an entangled
reference, and arbitrary slot isometries between marked times. -/
theorem reverse_prepared (hd : Disjoint A B)
    (ha : A.card ≤ Fintype.card T ^ 2) (hb : B.card ≤ Fintype.card T ^ 2)
    (he : ∀ i ∈ A ∪ B, b.family i = replaced T)
    {z : T × X → ℂ} (hz : weight z = 1) :
    ∑ p ∈ A, ∑ t ∈ B.filter (· < p), weight (test c p t (prepared c b.family z)) ≤
      9000 * ((A.card : ℝ) + B.card) / (Fintype.card T : ℝ)^2 :=
  reverse A B c hd ha hb he (prepared_mem c b z) ((prepared_weight c b z).trans hz)

end

end QuantumSwitch.Paper.Lower.Reverse
