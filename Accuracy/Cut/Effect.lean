import Accuracy.Cut.Reference
import Accuracy.Score.MatrixBounds
import Accuracy.Score.Order

/-! # Product and projection tests in half trace distance -/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score TwoSided

variable {I X Y : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def Good (E : CMatrix I) := 0 ≤ E ∧ E ≤ 1

theorem good_one : Good (1 : CMatrix I) := ⟨zero_le_one, le_rfl⟩

theorem good_projection {E : CMatrix I} (he : Eᴴ = E) (hp : E * E = E) : Good E := by
  refine ⟨?_, sub_nonneg.mp ?_⟩
  · simpa only [he,hp] using (posSemidef_self_mul_conjTranspose E).nonneg
  · have h := (posSemidef_self_mul_conjTranspose (1-E)).nonneg
    rwa [conjTranspose_sub, conjTranspose_one, he, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul, hp, sub_self, sub_zero] at h

omit [Fintype I] in
theorem Good.compl {E : CMatrix I} (h : Good E) : Good (1-E) :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

theorem Good.tensor {E : CMatrix I} {F : CMatrix X} (h : Good E) (g : Good F) :
    Good (E ⊗ₖ F) := by
  refine ⟨kron_nonneg h.1 g.1, (kron_mono_left h.2 g.1).trans ?_⟩
  simpa only [Matrix.one_kronecker_one] using
    kron_mono_right (show (0 : CMatrix I) ≤ 1 from zero_le_one) g.2

theorem Good.compress {E : CMatrix I} (h : Good E) (U : Matrix X I ℂ)
    (hu : ‖U‖ ≤ 1) : Good (U * E * Uᴴ) := by
  refine ⟨(h.1.posSemidef.mul_mul_conjTranspose_same U).nonneg, (sand_mono h.2 U).trans ?_⟩
  rw [Matrix.mul_one]
  have hm := (opNorm_le_one_iff_gram_le_one Uᴴ).mp (by rwa [l2_opNorm_conjTranspose])
  rwa [conjTranspose_conjTranspose] at hm

theorem Good.contraction {E : CMatrix I} (h : Good E) : ‖E‖ ≤ 1 := by
  let _ : CStarAlgebra (CMatrix I) := {}
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ h.1).mpr h.2

theorem Good.symmetry {E : CMatrix I} (h : Good E) : ‖(E + E) - 1‖ ≤ 1 := by
  have hs := h.1.posSemidef.isHermitian.eq
  have hc := mul_mono_left h.2 h.1 (Commute.refl E) (Commute.one_left _)
  rw [Matrix.one_mul] at hc
  rw [opNorm_le_one_iff_gram_le_one, conjTranspose_sub, conjTranspose_add, hs,
    conjTranspose_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.add_mul, Matrix.mul_add, sub_le_iff_le_add, sub_le_iff_le_add]
  have he := add_le_add (add_le_add hc hc) (add_le_add hc hc)
  convert he using 1
  abel

theorem effect_error {E R S : CMatrix I} {ε : ℝ} (h : Good E)
    (ht : R.trace = S.trace) (hd : traceNorm (R-S) ≤ 2*ε) :
    |(E * R).trace.re - (E * S).trace.re| ≤ ε := by
  have hu := dual_bound (R-S) _ zero_lt_one h.symmetry
  rw [one_mul, Matrix.trace_mul_comm, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    ht, sub_self, sub_zero] at hu
  have hb := (Complex.abs_re_le_norm _).trans (hu.trans hd)
  rw [Complex.add_re, Complex.sub_re] at hb
  rw [abs_le] at hb ⊢
  constructor <;> linarith

end QuantumSwitch.Accuracy.Cut
