import Accuracy.Cut.Product

/-!
# Bell errors from the product estimate

The mean test is the rank-one Bell projector. Encoding by V K contracts
the second factor. Normalization costs only the reciprocal of the ideal
data mass, which is at most 4/3 in the experiment.
-/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score TwoSided

variable {I T : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] [Nonempty I]
  {N : CMatrix (I × T)} {δ : ℝ}

omit [DecidableEq T] [DecidableEq I] [Nonempty I] in
theorem cycle (M : Matrix T I ℂ) (X : CMatrix I) (Y : CMatrix T) :
    (M * X * Mᴴ * Y).trace = (X * (Mᴴ * Y * M)).trace := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm M]
  simp only [Matrix.mul_assoc]

theorem Close.bell (h : Close N δ) {B : Matrix T I ℂ} (hb : ‖B‖ ≤ 1) :
    let M := (1 : CMatrix I) ⊗ₖ B
    ‖(M * (ket 1 * (ket 1)ᴴ) * Mᴴ * N).trace‖ ≤ 4*δ := by
  let M := (1 : CMatrix I) ⊗ₖ B
  let L := (traceTest (Mᴴ * N * M)).toContinuousLinearMap
  change ‖(M * (ket 1 * (ket 1)ᴴ) * Mᴴ * N).trace‖ ≤ _
  rw [cycle,← bell_integral]
  change ‖L (∫ U, pairUnitary U ∂unitaryHaarMeasure)‖ ≤ _
  rw [← L.integral_comp_comm pair_integrable]
  have hu (U : Matrix.unitaryGroup I ℂ) : ‖L (pairUnitary U)‖ ≤ 4 * δ := by
    change ‖(pairUnitary U * (Mᴴ * N * M)).trace‖ ≤ _
    rw [← cycle]
    unfold M pairUnitary
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    apply h.product
    · apply opNorm_unit_transpose
      rw [Matrix.l2_opNorm_conjTranspose]
      exact opNorm_le_one_of_isometry (unitary_left U)
    · exact (right_contraction (show ‖Bᴴ‖ ≤ 1 by rwa [Matrix.l2_opNorm_conjTranspose]) _).trans
        ((left_contraction hb _).trans (opNorm_le_one_of_isometry (unitary_left U)))
  simpa using norm_integral_le_of_norm_le_const (μ := unitaryHaarMeasure)
    (f := fun U => L (pairUnitary U)) (Filter.Eventually.of_forall hu)

omit [Nonempty I] in
theorem ket_mul (K : CMatrix I) :
    ket K = ((1 : CMatrix I) ⊗ₖ K) * ket 1 := by
  ext ⟨i,j⟩ _
  simp [ket,kappa,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul,mul_ite,mul_comm]

section Encoded
variable {T : Register} {N : CMatrix (I × T)} (V : ReferenceIsometry I T)
  {K L : CMatrix I} {p ε : ℝ}

omit [Nonempty I] in
theorem inBell_eq (K : CMatrix I) :
    let M := (1 : CMatrix I) ⊗ₖ (V.matrix * K)
    inBell V K = M * (ket 1 * (ket 1)ᴴ) * Mᴴ := by
  let U := (1 : CMatrix I) ⊗ₖ V.matrix
  let W := (1 : CMatrix I) ⊗ₖ K
  have he : (1 : CMatrix I) ⊗ₖ (V.matrix * K) = U * W := by
    simp only [U,W,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  dsimp only
  rw [inBell,ket_mul K,he]
  simp only [U,W,Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem Close.data_bell (h : Close N δ) (hk : ‖K‖ ≤ 1) :
    ‖(inBell V K * N).trace‖ ≤ 4 * δ := by
  rw [inBell_eq]
  exact h.bell ((left_contraction (opNorm_le_one_of_isometry V.isometry) K).trans hk)

theorem Close.normalized (h : Close N δ) (hk : ‖K‖ ≤ 1) (hc : 3/4 ≤ (code K).trace.re)
    (hd : 0 ≤ δ) : |(line V K * N).trace.re| ≤ 6 * δ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have hh : line V K = (((code K).trace.re : ℂ)⁻¹) • inBell V K := by
    rw [line,projector,inBell,Matrix.mul_smul,Matrix.smul_mul]
  rw [hh,Matrix.smul_mul,Matrix.trace_smul,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ (code K).trace.re),inv_mul_le_iff₀ (by linarith)]
  exact (h.data_bell V hk).trans (by nlinarith)

theorem Close.gap_test (h : Close N (4*ε)) (ht : Test p K L) (hp : p ≤ 1/8)
    (hε : 0 ≤ ε) : |(gap V K * N).trace.re| ≤ 28 * ε := by
  have hk : ‖K‖ ≤ 1 := by
    rw [opNorm_le_one_iff_gram_le_one,ht.complete]
    exact sub_le_self _ (posSemidef_conjTranspose_mul_self _).nonneg
  have hc : 3/4 ≤ (code K).trace.re := by linarith [(code_trace ht).2,code_trace_sum ht]
  have h₁ := h.normalized V hk hc (by positivity)
  have h₂ := h.weight (good_projection (E := V.matrix * V.matrixᴴ)
    (by simp [Matrix.conjTranspose_mul]) (by rw [Matrix.mul_assoc,
      ← Matrix.mul_assoc V.matrixᴴ,V.isometry,Matrix.one_mul]))
  rw [gap_split,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re]
  exact (abs_sub ..).trans ((add_le_add h₂ h₁).trans (by linarith))

end Encoded

end QuantumSwitch.Accuracy.Cut
