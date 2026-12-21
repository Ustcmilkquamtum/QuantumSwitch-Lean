import Accuracy.Optimal.Program.Simultaneous
import Accuracy.Optimal.Precision.Program.Submit

/-! # A matched tilt for every positive helper probability -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Program
open QIT Matrix Lower Lower.Frame Moments MeasureTheory Shared Gaussian Moments.Layers
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Precision
variable {k R : ℕ} [NeZero k] {g : Bit} {w : Fin k → ℂ} {ρ : ℝ}

def rate (ρ : ℝ) := ρ/(4+ρ)

theorem match_rate (hp : 0 < ρ) (hl : ρ ≤ 1) :
    0 < rate ρ ∧ rate ρ ≤ 1/4 ∧ rate ρ/(1-rate ρ*1) = ρ*(1/4) := by
  unfold rate
  have hd : 0 < 4+ρ := by positivity
  have ht := (div_le_iff₀ hd).mpr
    (show ρ ≤ (1/4)*(4+ρ) by linarith)
  refine ⟨by positivity,ht,?_⟩
  rw [div_eq_iff (by linarith : 1-ρ/(4+ρ)*1 ≠ 0)]
  field_simp
  ring

omit [NeZero k] in
theorem rays_in_block (g : Bit) (w : Fin k → ℂ) :
    ray (inc k g *ᵥ w) = inc k g * ray w * (inc k g)ᴴ := by
  rw [ray,ray,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,star_mulVec]

omit [NeZero k] in
theorem blocks_all (k : ℕ) :
    (∑ j : Bit, inc k j * (inc k j)ᴴ) = 1 := by
  ext ⟨g,x⟩ ⟨h,y⟩
  simp [inc,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,ite_and,ite_mul,
    Finset.sum_ite_irrel]
  split_ifs <;> grind

omit [NeZero k] in
theorem gram (U : Basis k) (g : Bit) (hw : lengthSq w = 1) (hp : 0 < ρ) (hl : ρ ≤ 1) :
    let F := U.val * groupShift g w (rate ρ)
    Fᴴ*F = 1 + (ρ*(1/4)) • (inc k g * ray w * (inc k g)ᴴ) := by
  dsimp only
  obtain ⟨ha,hb,he⟩ := match_rate hp hl
  have hv : lengthSq (inc k g *ᵥ w) = 1 :=
    (lengthSq_iso _ (inc_gram g k) w).trans hw
  have h := damp_posDef hv.le ha.le (by linarith)
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,
    show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property,Matrix.one_mul,
    groupShift,invRoot_adjoint,invRoot,CFC.sqrt_mul_sqrt_self _ h.inv.posSemidef.nonneg,
    damp_inverse hv.le ha.le (by linarith),hv,he,rays_in_block]

end QuantumSwitch.Accuracy.Optimal.Program
