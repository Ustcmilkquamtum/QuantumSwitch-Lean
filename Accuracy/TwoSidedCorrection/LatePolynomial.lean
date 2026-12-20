import Accuracy.TwoSidedCorrection.InsertionMap
import Accuracy.TwoSidedCorrection.ProgramComparison

/-!
# Late-program error for every second-order term

All occurrences of the projection are retained in order. The map F is
X ↦ E_P[H X H]. The estimate for its error follows from naturality on
the two program legs and its norm bound 2h.
-/

namespace QuantumSwitch.Accuracy.TwoSided

open Matrix Auxiliary Tracial
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {ι α β σ r : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype σ] [Fintype r]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [DecidableEq σ] [DecidableEq r]

def rotationQuadratic (F : Matrix α α ℂ → Matrix α α ℂ) (p q : Matrix α α ℂ) :=
  (F 1 * p - F p) + (p * F p - F p * p) +
    (2⁻¹ : ℂ) • ((F p * p - F (p * p)) - (p * F 1 * p - p * F p)) +
    F q + (F (p * q) - p * F q)

namespace Auxiliary.ResourceMoments

variable {χ : Matrix σ r ℂ} {H : Blocks ι σ} {h μ : ℝ} (m : ResourceMoments χ H h μ)

include m

theorem insertionMap_comparison {e : Matrix β α ℂ} {u c : ℝ}
    {P : Matrix (ι × β) (ι × β) ℂ} {p : Matrix (ι × α) (ι × α) ℂ}
    (g : ProgramComparison (spectator ι e) u P p c) :
    ProgramComparison (spectator ι e) u (insertionMap χ H P) (insertionMap χ H p) (2 * h * c) := by
  have hh : 0 ≤ 2 * h := by linarith [m.h_nonneg]
  refine ⟨(m.insertionMap_norm _).trans (mul_le_mul_of_nonneg_left g.upper hh),
    (m.insertionMap_norm _).trans (mul_le_mul_of_nonneg_left g.lower hh), ?_, ?_, ?_⟩
  · rw [← insertionMap_right, ← insertionMap_left, ← insertionMap_sub, mul_assoc]
    exact (m.insertionMap_norm _).trans (mul_le_mul_of_nonneg_left g.right hh)
  · rw [spectator_adjoint, ← insertionMap_right, ← insertionMap_left, ← insertionMap_sub,
      mul_assoc]
    simpa only [spectator_adjoint] using
      (m.insertionMap_norm ((spectator ι e)ᴴ * P - p * (spectator ι e)ᴴ)).trans
        (mul_le_mul_of_nonneg_left g.left hh)
  · rw [spectator_adjoint, ← insertionMap_left, ← insertionMap_right, ← insertionMap_sub,
      mul_assoc]
    simpa only [spectator_adjoint] using
      (m.insertionMap_norm ((spectator ι e)ᴴ * P * spectator ι e - p)).trans
        (mul_le_mul_of_nonneg_left g.bias hh)

theorem rotationQuadratic_comparison {e : Matrix β α ℂ} (he : eᴴ * e = 1) {u : ℝ} (hu : 0 ≤ u)
    {P Q : Matrix (ι × β) (ι × β) ℂ} {p q : Matrix (ι × α) (ι × α) ℂ}
    (gp : ProgramComparison (spectator ι e) u P p 2)
    (gq : ProgramComparison (spectator ι e) u Q q 1) :
    ProgramComparison (spectator ι e) u
      (rotationQuadratic (insertionMap χ H) P Q) (rotationQuadratic (insertionMap χ H) p q)
      (162 * h) := by
  have ie := spectator_isometry (ι := ι) he
  have f₁ := m.insertionMap_comparison (ProgramComparison.one ie hu)
  have fp := m.insertionMap_comparison gp
  have fq := m.insertionMap_comparison gq
  have fpp := m.insertionMap_comparison (gp.mul gp ie hu)
  have fpq := m.insertionMap_comparison (gp.mul gq ie hu)
  have x₁ := (f₁.mul gp ie hu).sub fp
  have x₂ := (gp.mul fp ie hu).sub (fp.mul gp ie hu)
  have x₃ := (((fp.mul gp ie hu).sub fpp).sub
    (((gp.mul f₁ ie hu).mul gp ie hu).sub (gp.mul fp ie hu))).smul (2⁻¹ : ℂ)
  have x₅ := fpq.sub (gp.mul fq ie hu)
  refine ((((x₁.add x₂).add x₃).add fq).add x₅).weaken hu ?_
  norm_num
  exact le_of_eq (by ring)

end Auxiliary.ResourceMoments

end

end QuantumSwitch.Accuracy.TwoSided
