import QuantumSwitch.Haar.Controls

/-!
# Testing a Haar error against a lowered polynomial

The nonholomorphic component vanishes in this pairing. Only the content
correction survives. This is the estimate needed to keep the quadratic
rank fraction in the mean interference in P.S3.4.
-/

open QIT Matrix MeasureTheory Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Paper.Lower.Sharp

open Haar

/-- The coefficient of the mixed products tends to zero at fixed rank
fraction whenever the budget is subquadratic. -/
def rate (d r q : ℕ) : ℝ := bernC ^ 2 * degreeCost (d*r) q q

theorem rate_nonneg (d r q : ℕ) : 0 ≤ rate d r q := by
  unfold rate degreeCost
  positivity

private theorem scaled_pair {x : ℂ} {b c t u s : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (h : ‖x‖ ≤ s * (Real.sqrt b * Real.sqrt c))
    (hu : t ^ 2 * c ≤ u) : 2 * (t * ‖x‖) ≤ s * (b + u) := by
  have hh := sq_nonneg (Real.sqrt b - t * Real.sqrt c)
  rw [sub_sq,Real.sq_sqrt hb,mul_pow,Real.sq_sqrt hc] at hh
  have hh' : 2 * t * (Real.sqrt b * Real.sqrt c) ≤ b + u := by linarith only [hh,hu]
  have h₁ := mul_le_mul_of_nonneg_left h ht
  have h₂ := mul_le_mul_of_nonneg_left hh' hs
  linarith only [h₁,h₂]

variable {I K R : Type} [Fintype I] [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype R] [DecidableEq R] [Nonempty R]
  (ι : K ↪ K × R) {n m q : ℕ} {F : I → Coeffs K R} {C : ℝ}

theorem chain_weak (H : OrbitBounds ι C) (hr : 2 ≤ Fintype.card R)
    (hf : ∀ t a b, BiHom n m (F t a b)) (hb : ∀ Y, ∑ t, sizeAt ι (F t) Y ≤ 1)
    (hn : n ≤ q) (hm : m ≤ q)
    (P : I × R × R → BiPoly (K × R) K) (hp : ∀ t, Lowered n m (P t)) :
    2 * ‖∑ t : I × R × R, bip (ev ι (P t))
      (factor K R • (chain ι (F t.1) t.2.1 t.2.2 -
        invSquare (K × R) • ev ι (opened (F t.1) t.2.1 t.2.2)))‖ ≤
      rate (Fintype.card K) (Fintype.card R) q *
        (sqSum (fun t => ev ι (P t)) + C) := by
  have h (t : I × R × R) := chain_extracts ι (card_gap K R hr)
    hn hm (hf t.1) t.2.1 t.2.2
  have hb' := fun z u hz hu =>
    phased_bound ι (n := fun _ => n) (m := fun _ => m) hf hb (z := z) (u := u) hz hu
  have ht := twisted_bound h hb' hp
  simp only [fun i => twistAll_one (hf i),mul_one] at ht
  have hcap := hb' 1 1 norm_one norm_one
  rw [mul_one] at hcap
  have h₀ : 0 ≤ meanCap ι := (sqSum_nonneg _).trans hcap
  have h₁ : ‖factor K R‖^2 * meanCap ι ≤ C := by rw [factor_sq]; exact H.paired
  have he := scaled_pair (sqSum_nonneg _) h₀ (norm_nonneg _) (correction_nonneg _ _ _) ht h₁
  have hd := correction_le (Fintype.card (K × R)) q q
  have hl := he.trans (mul_le_mul_of_nonneg_right hd (add_nonneg (sqSum_nonneg _) H.nonneg))
  rw [Fintype.card_prod] at hl
  simp only [bip_smul,bip_sub,← Finset.mul_sum,sum_sub_distrib,norm_mul]
  rw [norm_sub_rev]
  simpa only [rate,invSquare,div_eq_inv_mul,one_mul,mul_one,Fintype.card_prod] using hl

end QuantumSwitch.Paper.Lower.Sharp
