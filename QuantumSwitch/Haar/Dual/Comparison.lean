import QuantumSwitch.Haar.Dual.Estimate
import QuantumSwitch.Haar.Best

/-!
# Agreement with the independent energy proof

Within the applicable degree range, vanishing squared mass forces the
entire symmetric coefficient to vanish. This gives pointwise equality
on all unitary completions of the two projections.
-/

open Matrix QIT Finset Equiv
open scoped ComplexOrder MatrixOrder Kronecker ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar.Dual
open Young

variable {T K : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  {n : ℕ} (ι : K ↪ T)

omit [Nonempty T] in
theorem hs_zero {A : Type} [Fintype A] {M : CMatrix A} (h : hs M = 0) :
    M = 0 := by
  rw [hs_formula, sum_eq_zero_iff_of_nonneg (fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)] at h
  ext x y
  have hy := h y (mem_univ y)
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hy
  simpa using hy x (mem_univ x)

theorem symmetric_zero (hn : n ≤ Fintype.card T) {M : CMatrix (Words n T)}
    (hc : Symmetric M) (h : mass (coeff (rep n) M) = 0) : M = 0 := by
  rw [ordinary_mass M hc, sum_eq_zero_iff_of_nonneg (fun _ _ =>
    mul_nonneg (weight_nonneg _ _) (hs_nonneg _))] at h
  have hz (μ : YoungDiagram) (hμ : μ ∈ shapes n) : schur T n μ * M = 0 := by
    have hh := (colLen_le μ 0).trans ((mem_shapes.mp hμ).le.trans hn)
    have hp : (weight T μ) ≠ 0 := div_ne_zero
      (Nat.cast_ne_zero.mpr (specht_pos μ).ne') (Nat.cast_ne_zero.mpr (weyl_pos hh).ne')
    exact hs_zero ((mul_eq_zero.mp (h μ hμ)).resolve_left hp)
  have he := sum_eq_zero hz
  rwa [← Matrix.sum_mul, schur_sum, Matrix.one_mul] at he

theorem polynomial_zero (hn : n ≤ Fintype.card T) {p : Poly T K}
    (hp : p.IsHomogeneous n) (h : mass (evaluate ι p) = 0) : evaluate ι p = 0 := by
  obtain ⟨M,_,hc,he⟩ := symmetric_tensor ι hp
  rw [← he] at h ⊢
  rw [symmetric_zero hn hc h]
  funext U
  simp [coeff]

theorem degree_unique (hn : n - 1 ≤ Fintype.card T)
    {f : Func T} (hf : Continuous f) {p q : Poly T K}
    (hp : DegreeProjection ι n f p) (hq : DegreeProjection ι n f q) :
    evaluate ι p = evaluate ι q := by
  by_cases hz : n = 0
  · rw [hp.2.1 hz, hq.2.1 hz]
  have ht := Nat.pos_of_ne_zero hz
  have h₁ : (p - q).IsHomogeneous (n-1) := hp.1.sub hq.1
  have h₂ := hp.2.2 _ h₁ ht
  have h₃ := hq.2.2 _ h₁ ht
  have h₄ := (regular_evaluate ι (p-q)).continuous
  have he : pairing (evaluate ι (p-q)) (evaluate ι (p-q)) = 0 := by
    have hs : evaluate ι (p-q) = (f - evaluate ι q) - (f - evaluate ι p) := by
      funext U
      simp only [Pi.sub_apply, evaluate, map_sub]
      abel
    conv_lhs => arg 2; rw [hs]
    exact (pairing_sub h₄ (hf.sub (regular_evaluate ι q).continuous)
      (hf.sub (regular_evaluate ι p).continuous)).trans (by rw [h₃,h₂,sub_zero])
  rw [pairing_sq, Complex.ofReal_eq_zero] at he
  have h₅ := polynomial_zero ι hn h₁ he
  apply sub_eq_zero.mp
  rw [← h₅]
  funext U
  simp [evaluate]

variable [Fintype K] [DecidableEq K]

/-- Any degree projection constructed above also satisfies the stronger
orthogonality test against polynomials of arbitrary degree. This comparison
is separate from the proof of the dual Gram estimate. -/
theorem degree_projects (hn : n < Fintype.card T) (hk : Fintype.card K < Fintype.card T)
    {f : K → T → Poly T K} (hf : ∀ i a, (f i a).IsHomogeneous n)
    {q : Poly T K} (hq : DegreeProjection ι n (contraction ι f) q) :
    Projects ι (contraction ι f) (evaluate ι q) := by
  obtain ⟨p,hp,h₀,ho,_⟩ := conjugate_projection ι hk hf
  have h : DegreeProjection ι n (contraction ι f) p := ⟨hp,h₀,fun x _ _ => ho x⟩
  have hc := (regular_contraction ι f).continuous
  rw [degree_unique ι (by omega : n - 1 ≤ Fintype.card T) hc hq h]
  exact ⟨hc,⟨p,rfl⟩,ho⟩

/-- The dual route gives the existing best-approximation interface,
using its estimate only for comparison with this explicit candidate. -/
theorem project_bound (hn : n < Fintype.card T) (hk : Fintype.card K < Fintype.card T)
    {f : K → T → Poly T K} (hf : ∀ i a, (f i a).IsHomogeneous n)
    {g : Func T} (hg : Projects ι (contraction ι f) g) :
    mass (contraction ι f - g) ≤ ((Fintype.card T : ℝ) - Fintype.card K)⁻¹ *
        ∑ i, ∑ a, mass (evaluate ι (f i a)) := by
  obtain ⟨q,_,hb⟩ := residual_bound ι hk hn hf
  exact (hg.best q).trans hb

end QuantumSwitch.Haar.Dual
