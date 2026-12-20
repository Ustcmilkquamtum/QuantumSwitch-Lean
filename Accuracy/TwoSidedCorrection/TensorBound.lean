import Accuracy.TwoSidedCorrection.ContractionOperators

/-!
# Dimension-independent fourth moment after an ancillary contraction

For dimensions 1 and 2 the entrywise proof is independent of permutation
invariance. For d ≥ 3 the six coefficients are extracted from the actual
contractions of the tensor. Both cases use the same numerical constant.
-/

namespace QuantumSwitch.Accuracy.TwoSided.Auxiliary

open Matrix Finset Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β σ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype σ]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β]

private theorem sum_norm_bound {κ E : Type*} [Fintype κ] [SeminormedAddCommGroup E]
    {A : κ → E} {C : ℝ} (h : ∀ i, ‖A i‖ ≤ C) :
    ‖∑ i, A i‖ ≤ (Fintype.card κ : ℝ) * C :=
  (norm_sum_le _ _).trans (by simpa using sum_le_sum (s := univ) fun i _ => h i)

theorem blockTrace_bound {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖blockTrace U‖ ≤ (Fintype.card ι : ℝ) := by
  simpa only [blockTrace, mul_one] using sum_norm_bound (fun c => block_contraction hu c c)

omit [DecidableEq β] in
theorem column_energy_bound {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖columnEnergy U‖ ≤ (Fintype.card ι : ℝ) := by
  rw [column_energy_eq]
  have h (e : ι) : ‖(column U e)ᴴ * column U e‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    exact (mul_le_of_le_one_right (norm_nonneg _) (column_contraction hu e)).trans
      (column_contraction hu e)
  simpa only [mul_one] using sum_norm_bound h

/-- The exceptional dimension, proved without dividing by the Gram
determinant. This bound applies also to d = 1. -/
theorem small_dimension {ρ : Matrix σ σ ℂ} {H : Blocks ι σ} {μ : ℝ}
    (h : BlockMoment ρ H μ) (hd : Fintype.card ι ≤ 2) (hμ : 0 ≤ μ)
    {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖contract (tensor ρ H) U‖ ≤ 64 * μ := by
  let d := (Fintype.card ι : ℝ)
  have hterm (a f c e b k : ι) :
      ‖tensor ρ H a c e b k f • ((block U c b)ᴴ * block U k e)‖ ≤ μ := by
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.entry_bound _ _ _ _ _ _)
    have hb : ‖(block U c b)ᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]
      exact block_contraction hu c b
    exact (left_contraction hb _).trans (block_contraction hu k e)
  have hb (a f : ι) : ‖block (contract (tensor ρ H) U) a f‖ ≤ d * (d * (d * (d * μ))) := by
    rw [block_contract]
    exact sum_norm_bound fun c => sum_norm_bound fun e =>
      sum_norm_bound fun b => sum_norm_bound (hterm a f c e b)
  refine (norm_le_sum_blocks _).trans ?_
  have hsum := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun f _ => hb a f
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have hd' : d ≤ 2 := by unfold d; exact_mod_cast hd
  have hd0 : 0 ≤ d := by unfold d; positivity
  calc
    _ = d ^ 6 * μ := by change d * (d * (d * (d * (d * (d * μ))))) = _; ring
    _ ≤ 2 ^ 6 * μ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0 hd' _) hμ
    _ = _ := by norm_num

private theorem scaled_bound {X : Matrix α α ℂ} {s : ℂ} {b M : ℝ}
    (h : ‖X‖ ≤ b) (hs : b * ‖s‖ ≤ M) : ‖s • X‖ ≤ M := by
  rw [norm_smul, mul_comm]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans hs

private theorem add_bound {X Y : Matrix α α ℂ} {a b : ℝ} (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) :
    ‖X + Y‖ ≤ a + b := (norm_add_le _ _).trans (add_le_add hx hy)

theorem model_bound {ρ : Matrix σ σ ℂ} {H : Blocks ι σ} {μ : ℝ}
    (h : BlockMoment ρ H μ) (hd : 3 ≤ Fintype.card ι) (a b : Fin 3 → ℂ)
    (hm : tensor ρ H = model a b) {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖contract (tensor ρ H) U‖ ≤ 180 * μ := by
  let d := (Fintype.card ι : ℝ)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.coefficient_estimate hd a b hm
  have hi : ‖Uᴴ * U‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans hu
  have ht := blockTrace_bound hu
  have hf : ‖diagonal ι ((blockTrace U)ᴴ * blockTrace U)‖ ≤ d ^ 2 := by
    refine (tensor_one_norm _).trans ?_
    rw [l2_opNorm_conjTranspose_mul_self, ← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) ht _
  have hl : ‖diagonal ι (blockTrace U)ᴴ * U‖ ≤ d := by
    refine (right_contraction hu _).trans ((tensor_one_norm _).trans ?_)
    rwa [l2_opNorm_conjTranspose]
  have hr : ‖Uᴴ * diagonal ι (blockTrace U)‖ ≤ d := by
    have hu' : ‖Uᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
    exact (left_contraction hu' _).trans ((tensor_one_norm _).trans ht)
  have he : ‖diagonal ι (columnEnergy U)‖ ≤ d :=
    (tensor_one_norm _).trans (column_energy_bound hu)
  rw [hm, contract_model]
  have h₀' : 1 * ‖a 0‖ ≤ 30 * μ := by rwa [one_mul]
  refine (add_bound (add_bound (add_bound (add_bound (add_bound (scaled_bound hi h₀')
    (scaled_bound hf h₁)) (scaled_bound (reverse_bound hu) h₂)) (scaled_bound hl (h₃ 0)))
    (scaled_bound hr (h₃ 1))) (scaled_bound he (h₃ 2))).trans ?_
  exact le_of_eq (by ring)

theorem tensor_bound {ρ : Matrix σ σ ℂ} {H : Blocks ι σ} {μ : ℝ}
    (h : BlockMoment ρ H μ) (hμ : 0 ≤ μ)
    (hm : 3 ≤ Fintype.card ι → ∃ a b, tensor ρ H = model a b)
    {U : Matrix (ι × β) (ι × α) ℂ} (hu : ‖U‖ ≤ 1) :
    ‖contract (tensor ρ H) U‖ ≤ 180 * μ := by
  by_cases hd : 3 ≤ Fintype.card ι
  · obtain ⟨a,b,he⟩ := hm hd
    exact model_bound h hd a b he hu
  · exact (small_dimension h (by omega) hμ hu).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hμ)

end

end QuantumSwitch.Accuracy.TwoSided.Auxiliary
