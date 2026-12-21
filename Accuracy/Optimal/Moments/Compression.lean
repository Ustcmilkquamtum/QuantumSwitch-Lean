import Accuracy.Optimal.Moments.Expectation
import Accuracy.Lower.Frame.MatrixBounds

/-! # Bounding a generator matrix by its uncompressed symbol -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Lower Lower.Frame Shared Gaussian MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {T I X : Type} [Fintype T] [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem Expect.pair {F : (T × T → ℂ) → CMatrix X} {A : CMatrix X}
    (h : Expect F A) (u v : X → ℂ) :
    Integrable (fun x => (overlap u (F x *ᵥ v)).re) (standard (T × T)) ∧
      (∫ x, (overlap u (F x *ᵥ v)).re ∂standard (T × T)) = (overlap u (A *ᵥ v)).re := by
  refine ⟨(h.int.form u v).re,?_⟩
  rw [← h.mean]
  exact (integral_re (h.int.form u v)).trans (congrArg Complex.re (meanMat_form h.int u v).symm)

omit [DecidableEq X] in
theorem energy_scalar (a : ℝ) (B : CMatrix X) (v : X → ℂ) :
    energy (a • B) v = a * energy B v := by
  rw [← Complex.coe_smul,energy,Matrix.smul_mulVec,overlap_smul_right,Complex.re_ofReal_mul,energy]

theorem energy_gram (B : CMatrix X) (v : X → ℂ) : energy (Bᴴ * B) v = weight (B *ᵥ v) := by
  rw [← energy_one,energy_pull,Matrix.mul_one]

theorem compress_point {B : CMatrix X} (hb : B.PosSemidef) (A : CMatrix I) {b : ℝ}
    (h : ‖A‖^2 ≤ b) (u v : I × X → ℂ) :
    2 * (overlap u ((A ⊗ₖ B) *ᵥ v)).re ≤
      energy ((1 : CMatrix I) ⊗ₖ B) u + energy ((1 : CMatrix I) ⊗ₖ (b • B)) v := by
  let P := (1 : CMatrix I) ⊗ₖ CFC.sqrt B
  have hp : Pᴴ * P = (1 : CMatrix I) ⊗ₖ B := by
    unfold P
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self _ hb.nonneg]
  have hf : Pᴴ * ((A ⊗ₖ (1 : CMatrix X)) * P) = A ⊗ₖ B := by
    unfold P
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,
      CFC.sqrt_mul_sqrt_self _ hb.nonneg]
  rw [← hf,← Matrix.mulVec_mulVec,adjoint_pair,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mulVec_mulVec,Matrix.kronecker_smul,energy_scalar,← hp,energy_gram,energy_gram]
  have ht := ((Bound.of_norm A).mono h).tensor_right (Z := X) (P *ᵥ v)
  linarith only [ht,overlap_re_le (P *ᵥ u) ((A ⊗ₖ (1 : CMatrix X)) *ᵥ P *ᵥ v)]

theorem compress {F : (T × T → ℂ) → CMatrix X} {B : CMatrix X}
    {S : (T × T → ℂ) → CMatrix I} {b : (T × T → ℂ) → ℝ} {A : CMatrix (I × X)}
    (hp : ∀ x, (F x).PosSemidef) (ht : Expect F 1)
    (hf : Expect (fun x => S x ⊗ₖ F x) A) (hb : Expect (fun x => b x • F x) B)
    (h : ∀ x, ‖S x‖^2 ≤ b x) (v : I × X → ℂ) :
    weight (A *ᵥ v) ≤ energy ((1 : CMatrix I) ⊗ₖ B) v := by
  let u := A *ᵥ v
  obtain ⟨hi,he⟩ := hf.pair u v
  obtain ⟨hiu,heu⟩ := ht.left.energy u
  obtain ⟨hiv,hev⟩ := hb.left.energy v
  have hh := integral_mono (hi.const_mul 2) (hiu.add hiv) fun x =>
    compress_point (hp x) (S x) (h x) u v
  rw [integral_const_mul,he] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add hiu hiv,heu,hev,Matrix.one_kronecker_one,energy_one] at hh
  unfold u at hh
  rw [overlap_self,Complex.ofReal_re] at hh
  linarith only [hh]

end QuantumSwitch.Accuracy.Optimal.Moments
