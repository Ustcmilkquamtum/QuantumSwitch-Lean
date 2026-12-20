import QuantumSwitch.Haar.Dual.Orthogonal

/-!
# Exact dual contraction formula and reciprocal gap estimate

These are the one-unitary versions used in P.S3.6 and A.S5. The proof
works with the full permutation multiplicities throughout. On each
diagram the row and column coefficient block has squared Frobenius norm
scaled in the normalized Specht basis. This accounts for the multiplier
f_mu in the Gram weight f_mu / h_mu.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype K] [DecidableEq K] {n d : ℕ} (ι : K ↪ T)

def sectorCost (d : ℕ) (M : CMatrix (Space T n)) (μ : YoungDiagram) : ℝ :=
  weight T μ / factor d μ * hs (Q T n * (amp T (schur T n μ) * M) * Q T n)

omit [Nonempty T] [DecidableEq K] in
theorem sector_bound (hT : Fintype.card T = d+1) (hk : Fintype.card K < Fintype.card T)
    (M : CMatrix (Space T n)) (μ : YoungDiagram)
    (h : Fintype.card K < μ.colLen 0 → amp T (schur T n μ) * M = 0) :
    sectorCost d M μ ≤ ((Fintype.card T : ℝ) - Fintype.card K)⁻¹ *
      (weight T μ * hs (amp T (schur T n μ) * M)) := by
  by_cases hd : μ.colLen 0 ≤ Fintype.card K
  · have ht : 0 < factor d μ :=
      lt_of_lt_of_le (by have : (Fintype.card K : ℝ) < Fintype.card T := by exact_mod_cast hk
                         rw [hT] at this
                         push_cast at this
                         linarith) (factor_ge hd (by omega))
    unfold sectorCost
    rw [div_eq_mul_inv, mul_comm (weight T μ), mul_assoc]
    exact mul_le_mul (fixed_le hT hk hd)
      (mul_le_mul_of_nonneg_left (hs_compress _) (weight_nonneg _ _))
      (mul_nonneg (weight_nonneg _ _) (hs_nonneg _))
      ((inv_nonneg.mpr ht.le).trans (fixed_le hT hk hd))
  · simp [sectorCost, h (lt_of_not_ge hd), hs]

omit [DecidableEq K] in
theorem input_mass (M : K → T → CMatrix (Words n T))
    (hc : ∀ i a, Symmetric (M i a)) :
    (∑ i, ∑ a, mass (coeff (rep n) (M i a))) =
      ∑ μ ∈ shapes n, weight T μ * hs (amp T (schur T n μ) * stack ι M) := by
  simp only [fun i a => ordinary_mass (M i a) (hc i a), stack_left, stack_hs,
    Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]

theorem stack_bound (hT : Fintype.card T = d+1) (hk : Fintype.card K < Fintype.card T)
    (M : K → T → CMatrix (Words n T)) (hc : ∀ i a, Symmetric (M i a))
    (hh : ∀ i a, Columns ι (M i a)) :
    ∑ μ ∈ shapes n, sectorCost d (stack ι M) μ ≤
      ((Fintype.card T : ℝ) - Fintype.card K)⁻¹ * ∑ i, ∑ a, mass (coeff (rep n) (M i a)) := by
  rw [input_mass ι M hc, Finset.mul_sum]
  exact sum_le_sum fun μ hμ => sector_bound hT hk _ μ (stack_height ι M hc hh (mem_shapes.mp hμ))

/-- Matrix version of P.S3.6 and A.S5. The formula uses adjoint coefficients,
so the block conventions here agree with those of the accuracy note. -/
theorem projection_formula (hT : Fintype.card T = d+1) (hk : Fintype.card K < Fintype.card T)
    (hn : n < Fintype.card T) {f : K → T → Poly T K} (hf : ∀ i a, (f i a).IsHomogeneous n) :
    ∃ (M : K → T → CMatrix (Words n T)) (q : Poly T K),
      (∀ i a, Columns ι (M i a)) ∧ (∀ i a, Symmetric (M i a)) ∧
      (∀ i a, coeff (rep n) (M i a) = evaluate ι (f i a)) ∧
      DegreeProjection ι n (contraction ι f) q ∧
      contraction ι f - evaluate ι q = coeff (rho n) (Q T n * stack ι M * Q T n) ∧
      mass (contraction ι f - evaluate ι q) = ∑ μ ∈ shapes n, sectorCost d (stack ι M) μ ∧
      mass (contraction ι f - evaluate ι q) ≤ ((Fintype.card T : ℝ) - Fintype.card K)⁻¹ *
        ∑ i, ∑ a, mass (evaluate ι (f i a)) := by
  choose M hh hc he using fun i a => symmetric_tensor ι (hf i a)
  have hE := stack_equivariant ι M hc
  obtain ⟨q,hq,hres⟩ := projects ι (stack ι M) (stack_columns ι M hh) hE
  rw [stack_coeff ι M he] at hq hres
  refine ⟨M,q,hh,hc,he,hq,hres,?_,?_⟩
  · rw [hres, dual_mass hT hn _ hE]; rfl
  · rw [hres, dual_mass hT hn _ hE]
    simpa only [he, sectorCost] using stack_bound ι hT hk M hc hh

theorem residual_bound (hk : Fintype.card K < Fintype.card T) (hn : n < Fintype.card T)
    {f : K → T → Poly T K} (hf : ∀ i a, (f i a).IsHomogeneous n) :
    ∃ q : Poly T K, DegreeProjection ι n (contraction ι f) q ∧
      mass (contraction ι f - evaluate ι q) ≤ ((Fintype.card T : ℝ) - Fintype.card K)⁻¹ *
        ∑ i, ∑ a, mass (evaluate ι (f i a)) := by
  obtain ⟨_,q,_,_,_,hq,_,_,hb⟩ := projection_formula ι
    (d := Fintype.card T - 1) (by omega) hk hn hf
  exact ⟨q,hq,hb⟩

theorem vector_residual_bound {A : Type} [Fintype A]
    (hk : Fintype.card K < Fintype.card T) (hn : n < Fintype.card T)
    {f : A → K → T → Poly T K} (hf : ∀ z i a, (f z i a).IsHomogeneous n) :
    ∃ q : A → Poly T K, (∀ z, DegreeProjection ι n (contraction ι (f z)) (q z)) ∧
      ∑ z, mass (contraction ι (f z) - evaluate ι (q z)) ≤
        ((Fintype.card T : ℝ) - Fintype.card K)⁻¹ *
          ∑ i, ∑ a, ∑ z, mass (evaluate ι (f z i a)) := by
  choose q hq hb using fun z => residual_bound ι hk hn (hf z)
  refine ⟨q,hq,(sum_le_sum (fun z _ => hb z)).trans_eq ?_⟩
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end QuantumSwitch.Haar.Dual
