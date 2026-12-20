import Accuracy.Cut.OneEffect

/-! # Testing products of arbitrary contractions using four effects -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker ComplexStarModule
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score

variable {I T : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]

theorem difference_effects {A : CMatrix T} (ha : A.IsHermitian) (h : ‖A‖ ≤ 1) :
    ∃ E F, Good E ∧ Good F ∧ A = E-F := by
  let E := (1/2 : ℝ) • ((1 : CMatrix T)+A)
  let F := (1/2 : ℝ) • ((1 : CMatrix T)-A)
  obtain ⟨hl,hu⟩ := interval ha h
  have he : 0 ≤ E := smul_nonneg (by norm_num) (by rw [add_comm]; exact neg_le_iff_add_nonneg.mp hl)
  have hf : 0 ≤ F := smul_nonneg (by norm_num) (sub_nonneg.mpr hu)
  have hs : E+F = 1 := by unfold E F; module
  exact ⟨E,F,⟨he,by rw [← hs]; exact le_add_of_nonneg_right hf⟩,
    ⟨hf,by rw [← hs]; exact le_add_of_nonneg_left he⟩,by unfold E F; module⟩

theorem decomposition {A : CMatrix T} (h : ‖A‖ ≤ 1) :
    ∃ E F G H, Good E ∧ Good F ∧ Good G ∧ Good H ∧
      A = (E-F) + Complex.I • (G-H) := by
  obtain ⟨E,F,he,hf,hr⟩ := difference_effects (A := (ℜ A : CMatrix T))
    (realPart A).property ((realPart.norm_le A).trans h)
  obtain ⟨G,H,hg,hh,hi⟩ := difference_effects (A := (ℑ A : CMatrix T))
    (imaginaryPart A).property ((imaginaryPart.norm_le A).trans h)
  exact ⟨E,F,G,H,he,hf,hg,hh,by rw [← hr,← hi, realPart_add_I_smul_imaginaryPart]⟩

def Close (N : CMatrix (I × T)) (δ : ℝ) :=
  ∀ E : CMatrix T, Good E → traceNorm (pick E N) ≤ δ

variable {N : CMatrix (I × T)} {δ : ℝ}

theorem Close.weight (h : Close N δ) {E : CMatrix T} (he : Good E) :
    |(((1 : CMatrix I) ⊗ₖ E) * N).trace.re| ≤ δ := by
  rw [← pick_trace]
  exact (abs_real_trace_le _).trans (h E he)

theorem Close.product (h : Close N δ) {A : CMatrix I} {B : CMatrix T}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖((A ⊗ₖ B) * N).trace‖ ≤ 4 * δ := by
  have ht (E : CMatrix T) (he : Good E) : ‖((A ⊗ₖ E) * N).trace‖ ≤ δ := by
    rw [← pick_tensor,Matrix.trace_mul_comm]
    exact (dual_bound _ _ zero_lt_one ha).trans (by rw [one_mul]; exact h E he)
  have hd (E F : CMatrix T) (he : Good E) (hf : Good F) :
      ‖((A ⊗ₖ (E-F)) * N).trace‖ ≤ 2*δ := by
    rw [kron_sub,Matrix.sub_mul,Matrix.trace_sub,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (ht E he) (ht F hf))
  obtain ⟨E,F,G,H,he,hf,hg,hh,rfl⟩ := decomposition hb
  rw [Matrix.kronecker_add, Matrix.kronecker_smul,Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Complex.norm_I,one_mul,show 4 * δ = 2*δ + 2*δ by ring]
  exact add_le_add (hd E F he hf) (hd G H hg hh)

end QuantumSwitch.Accuracy.Cut
