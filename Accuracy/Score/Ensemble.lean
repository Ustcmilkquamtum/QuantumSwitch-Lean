import Accuracy.Score.Physical

/-! # Summed score obstruction for arbitrary finite families of low branches -/

noncomputable section
namespace QuantumSwitch.Accuracy.Score
open Matrix QIT MeasureTheory Young.Bell
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

structure Test (p : ℝ) (K L : CMatrix I) : Prop where
  positive : 0 ≤ L
  lower : p • (1 : CMatrix I) ≤ Lᴴ * L
  upper : Lᴴ * L ≤ (2*p) • (1 : CMatrix I)
  complete : Kᴴ*K = 1 - Lᴴ * L

omit [Nonempty I] in
theorem test_sqrt {p : ℝ} (hp : 0 < p) (hq : p ≤ 1/4) {x : Raw I}
    (hx : ‖scaled x‖ ≤ 1/2) (U : Matrix.unitaryGroup I ℂ) :
    Test p (U.valᵀ * CFC.sqrt (success p x)) (CFC.sqrt (erasure p x)) := by
  have hh : (U.valᵀ)ᴴ * U.valᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
      show U.val * U.valᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.property, transpose_one]
  have he : (CFC.sqrt (erasure p x))ᴴ * CFC.sqrt (erasure p x) = erasure p x := by
    rw [sqrt_adjoint, CFC.sqrt_mul_sqrt_self _ (erasure_posDef hp hx).posSemidef.nonneg]
  refine ⟨CFC.sqrt_nonneg _, ?_, ?_, ?_⟩
  · rw [he]; exact (erasure_bounds hp.le hx).1
  · rw [he]; exact (erasure_bounds hp.le hx).2
  · rw [he, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U.valᵀ, hh,
      Matrix.one_mul, sqrt_adjoint, CFC.sqrt_mul_sqrt_self _
        (success_posDef hp.le hq hx).posSemidef.nonneg]
    rfl

def prediction (w : ℝ) (L : CMatrix I) : CMatrix I :=
  ((w : ℂ) / Fintype.card I) • center (Lᴴ * L)ᵀ

omit [Nonempty I] in
theorem target_prediction (w : ℝ) {p : ℝ} (hp : 0 < p) {x : Raw I}
    (hx : ‖scaled x‖ ≤ 1/2) :
    target p w x = prediction w (CFC.sqrt (erasure p x)) := by
  rw [target, prediction, sqrt_adjoint, CFC.sqrt_mul_sqrt_self _
    (erasure_posDef hp hx).posSemidef.nonneg]

def centering (I : Type) [Fintype I] [DecidableEq I] : MatrixMap I I where
  toFun := center
  map_add' M N := by
    rw [center, center, center, scalar, scalar, scalar, Matrix.trace_add, add_div, add_smul]
    abel
  map_smul' := center_smul

variable {J : Type} {m q : J → ℕ} (F : ∀ j, Branch I (m j) (q j)) (s : Finset J)
def physical (K L : CMatrix I) := ∑ j ∈ s, marginal (F j) K L

def response (p : ℝ) (x : Raw I) := ∑ j ∈ s, meanResponse (F j) p x

theorem physical_integrable (S L : CMatrix I) :
    Integrable (fun U : Matrix.unitaryGroup I ℂ => physical F s (U.valᵀ * S) L)
      unitaryHaarMeasure :=
  integrable_finsetSum s fun j _ => marginal_integrable (F j) S L

theorem response_eq {p : ℝ} (hp : 0 < p) (hq : p ≤ 1/4) {x : Raw I}
    (hx : ‖scaled x‖ ≤ 1/2) :
    response F s p x = ∫ U : Matrix.unitaryGroup I ℂ,
      physical F s (U.valᵀ * CFC.sqrt (success p x)) (CFC.sqrt (erasure p x))
        ∂unitaryHaarMeasure := by
  unfold physical response
  rw [integral_finsetSum s (fun j _ => marginal_integrable (F j) _ _)]
  exact Finset.sum_congr rfl fun j _ => meanResponse_eq _ (by
    rw [sqrt_adjoint, CFC.sqrt_mul_sqrt_self _ (success_posDef hp.le hq hx).posSemidef.nonneg])
    (by rw [sqrt_adjoint, CFC.sqrt_mul_sqrt_self _ (erasure_posDef hp hx).posSemidef.nonneg])

theorem response_mass {p b : ℝ} (hp : 0 < p) (hq : p ≤ 1/4)
    (hb : ∀ K L, Test p K L → (physical F s K L).trace.re ≤ b)
    {x : Raw I} (hx : ‖scaled x‖ ≤ 1/2) : (response F s p x).trace.re ≤ b := by
  let S := CFC.sqrt (success p x)
  let L := CFC.sqrt (erasure p x)
  let R := fun U : Matrix.unitaryGroup I ℂ => physical F s (U.valᵀ * S) L
  let T := (traceTest (1 : CMatrix I)).toContinuousLinearMap
  have hi : Integrable R unitaryHaarMeasure := physical_integrable F s S L
  have he : T (response F s p x) = ∫ U, T (R U) ∂unitaryHaarMeasure := by
    rw [response_eq F s hp hq hx]; exact (T.integral_comp_comm hi).symm
  have ht (M : CMatrix I) : T M = M.trace := by
    change (M * 1).trace = _; simp
  rw [← ht, he]
  have hi' := T.integrable_comp hi
  change RCLike.re (∫ U, T (R U) ∂unitaryHaarMeasure) ≤ b
  rw [← integral_re hi']
  refine (integral_mono hi'.re (integrable_const b) ?_).trans (by simp)
  intro U
  change (T (R U)).re ≤ b
  rw [ht]
  exact hb _ _ (test_sqrt hp hq hx U)

theorem response_error {p w δ : ℝ} (hp : 0 < p) (hq : p ≤ 1/4)
    (he : ∀ K L, Test p K L → traceNorm (center (physical F s K L) - prediction w L) ≤ δ)
    {x : Raw I} (hx : ‖scaled x‖ ≤ 1/2) :
    traceNorm (target p w x - center (response F s p x)) ≤ δ := by
  rw [← traceNorm_neg, neg_sub, response_eq F s hp hq hx, target_prediction w hp hx]
  exact traceNorm_processed_const_le (centering I) _ (physical_integrable F s _ _)
    (fun U => he _ _ (test_sqrt hp hq hx U))

theorem obstruction {p w δ α b : ℝ} {ℓ : ℕ}
    (ha : 0 ≤ α) (hp : 0 < p) (hq : p ≤ 1/4) (hd : 0 ≤ δ)
    (hF : ∀ j ∈ s, low α (Γ I (m j)) * F j = F j)
    (hℓ : ∀ j ∈ s, q j ≤ ℓ)
    (hb : ∀ K L, Test p K L → (physical F s K L).trace.re ≤ b)
    (he : ∀ K L, Test p K L → traceNorm (center (physical F s K L) - prediction w L) ≤ δ) :
    w * p / 2 * (1 - 1 / (Fintype.card I : ℝ)^2) ≤ scoreCost I α p ℓ * b + 1024 * δ := by
  have hs := centered_smooth_sum (f := fun j => meanResponse (F j) p) (s := s)
    (fun j _ => meanResponse_smooth (F j) p)
  refine compare (smooth_target p w) hs hd (fun _ hx => response_error F s hp hq he hx)
    (fun x _ => (target_score p w x).ge) ?_
  intro x hx
  refine (centered_score_sum (s := s) (f := fun j => meanResponse (F j) p)
    (fun j _ => meanResponse_smooth (F j) p) (fun j hj =>
      meanResponse_bound (hF j hj) ha hp hq (hℓ j hj) hx)).trans ?_
  exact mul_le_mul_of_nonneg_left (response_mass F s hp hq hb hx)
    (scoreCost_nonneg I ha hp.le ℓ)

end QuantumSwitch.Accuracy.Score
