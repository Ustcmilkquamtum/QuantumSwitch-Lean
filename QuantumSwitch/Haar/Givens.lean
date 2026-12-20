import QIT.Symmetry.UnitaryTwirl
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Right derivatives in a matrix-unit direction

On a unitary frame the two real curves have infinitesimal generators
Eᵢⱼ − Eⱼᵢ and i(Eᵢⱼ + Eⱼᵢ). The complexified derivative and its Haar adjoint
are recovered from these two real directions. We take derivatives in the
uniform norm on continuous functions, so averaging is a bounded linear
operation. All formulas include diagonal matrix units.
-/

open QIT Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Haar

variable {E : Type} [Fintype E] [DecidableEq E]

abbrev Frame (E : Type) [Fintype E] [DecidableEq E] := Matrix.unitaryGroup E ℂ

/-- False selects the real rotation and true the imaginary rotation. -/
def generator (i j : E) (p : Bool) : CMatrix E :=
  if p then Complex.I • (Matrix.single i j 1 + Matrix.single j i 1)
  else Matrix.single i j 1 - Matrix.single j i 1

omit [Fintype E] in
theorem generator_skew (i j : E) (p : Bool) :
    star (generator i j p) = -generator i j p := by
  cases p <;> simp [generator, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
    Complex.conj_I, Matrix.single_neg, add_comm]

def rotation (i j : E) (p : Bool) (t : ℝ) : Frame E :=
  ⟨NormedSpace.exp (t • generator i j p),
    by
      let _ : NormedAlgebra ℚ (CMatrix E) := .restrictScalars ℚ ℂ (CMatrix E)
      apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      rw [skewAdjoint.mem_iff, star_smul, generator_skew, star_trivial, smul_neg]⟩

@[simp] theorem rotation_zero (i j : E) (p : Bool) : rotation i j p 0 = 1 := by
  apply Subtype.ext
  change NormedSpace.exp ((0 : ℝ) • generator i j p) = (1 : CMatrix E)
  simp

theorem rotation_deriv (i j : E) (p : Bool) :
    HasDerivAt (fun t => (rotation i j p t).val) (generator i j p) 0 := by
  simpa [rotation] using hasDerivAt_exp_smul_const (generator i j p) (0 : ℝ)

variable [Nonempty E] {i j : E} {p : Bool} {f d g e : Frame E → ℂ}

/-- One real derivative in the sup norm on the unitary group. -/
def Along (i j : E) (p : Bool) (f d : Frame E → ℂ) : Prop :=
  ∃ (F : ℝ → C(Frame E, ℂ)) (D : C(Frame E, ℂ)),
    (∀ t V, F t V = f (V * rotation i j p t)) ∧
    (∀ V, D V = d V) ∧ HasDerivAt F D 0

namespace Along

omit [Nonempty E] in
theorem continuous (hf : Along i j p f d) : Continuous f := by
  obtain ⟨F, D, hF, _, _⟩ := hf
  have he : f = F 0 := by funext V; simp [hF]
  exact he ▸ (F 0).continuous

omit [Nonempty E] in
theorem continuous_deriv (hf : Along i j p f d) : Continuous d := by
  obtain ⟨F, D, _, hD, _⟩ := hf
  rw [← funext hD]
  exact D.continuous

theorem const (i j : E) (p : Bool) (z : ℂ) : Along i j p (fun _ => z) (fun _ => 0) :=
  ⟨fun _ => ContinuousMap.const _ z, 0, fun _ _ => rfl, fun _ => rfl, hasDerivAt_const _ _⟩

private def entryMap (a k : E) : CMatrix E →L[ℝ] C(Frame E, ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ⟨fun V => (V.val * A) a k,
        (continuous_subtype_val.matrix_mul continuous_const).matrix_elem _ _⟩
      map_add' := by intro A B; ext V; simp [Matrix.mul_add]
      map_smul' := by intro t A; ext V; simp }

theorem entry (i j : E) (p : Bool) (a k : E) :
    Along i j p (fun V => V.val a k) (fun V => (V.val * generator i j p) a k) := by
  refine ⟨fun t => entryMap a k (rotation i j p t).val,
    entryMap a k (generator i j p), fun _ _ => rfl, fun _ => rfl, ?_⟩
  exact (entryMap a k).hasFDerivAt.comp_hasDerivAt _ (rotation_deriv i j p)

end Along
end QuantumSwitch.Haar
