import Accuracy.Optimal.Precision.Target

/-!
# Moving one derivative to the projected bra

The answer projection acts on the visible wire and the released test
acts on its complement, which includes the reference. They commute
before and after differentiation. Projecting the ket onto the wrong
group leaves only its residual.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Function
open scoped Kronecker
set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open World Film MeasureTheory

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Target

variable (a : Tag K) (b c d : Bit) (l : Label K) (p : Pair k)

abbrev Output (k K : ℕ) (X : Type) := Film k K (WireOut k K × X)

def latent (M : CMatrix X) : Output k K X →ₗ[ℂ] Output k K X :=
  Film.act ((1 : CMatrix (WireOut k K)) ⊗ₖ M)

variable [NeZero k]

def project : Output k K X →ₗ[ℂ] Output k K X :=
  Film.apply (fun w => proj a b c w ⊗ₖ (1 : CMatrix X))
    (fun i j => (cont a b c i.1 j.1).mul continuous_const)

variable (x y : Output k K X) (M : CMatrix X)

@[simp] theorem project_at (w : World k K) : project a b c x w =
    (proj a b c w ⊗ₖ (1 : CMatrix X)) *ᵥ x w := rfl

omit [DecidableEq X] [NeZero k] in
@[simp] theorem latent_at (w : World k K) : latent M x w =
    ((1 : CMatrix (WireOut k K)) ⊗ₖ M) *ᵥ x w := rfl

theorem project_adj : (project a b c x).duet y = x.duet (project a b c y) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [project_at]
  rw [adjoint_pair,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,proj_adjoint]

omit [DecidableEq X] in
theorem latent_adj : x.duet (latent M y) = (latent Mᴴ x).duet y := by
  rw [latent,latent,duet_act,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem project_latent : project a b c (latent M x) = latent M (project a b c x) := by
  apply ContinuousMap.ext
  intro w
  rw [project_at,latent_at,latent_at,project_at,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.one_mul,Matrix.mul_one]

theorem project_sq : project a b c (project a b c x) = project a b c x := by
  apply ContinuousMap.ext
  intro w
  rw [project_at,project_at,Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,proj_mul]

theorem project_ortho (h : c ≠ d) : project a b c (project a b d x) = 0 := by
  apply ContinuousMap.ext
  intro w
  rw [project_at,project_at,Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,
    proj_zero a b c d h,Matrix.zero_kronecker,Matrix.zero_mulVec]
  rfl

theorem project_mass : (project a b c x).mass ≤ x.mass := by
  have ht := duet_sq (project a b c x) x
  have hh : (project a b c x).duet x = ((project a b c x).mass : ℂ) := by
    rw [← duet_self,project_adj a b c x (project a b c x),
      project_sq,project_adj]
  rw [hh,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  nlinarith [mass_nonneg x]

theorem wrong_mass (h : c ≠ d) :
    (project a b c x).mass ≤ (x-project a b d x).mass := by
  simpa only [map_sub,project_ortho a b c d x h,sub_zero] using
    project_mass a b c (x-project a b d x)

def crossing : ℂ :=
  ∫ w, overlap ((bridge a b d c l p.swap w ⊗ₖ (1 : CMatrix X)) *ᵥ x w)
    (latent M y w) ∂law k K

theorem transfer {u v r s : Output k K X} (h : c ≠ d)
    (hx : Moves l c d p x u v) (hy : Moves l c d p y r s) :
    x.duet (latent M r) =
      (x - project a b c x).duet (latent M r) +
      (latent Mᴴ v).duet (project a b c y) +
      crossing a b c d l p x y M := by
  have hp := (revolving a b c d l p h).tensor (1 : CMatrix X)
  have he := (hx.apply hp).adjoint (hy.act ((1 : CMatrix (WireOut k K)) ⊗ₖ M))
  change (project a b c x).duet (latent M r) =
    (_ + project a b c v).duet (latent M y) at he
  rw [duet_add_left,project_adj a b c v,project_latent a b c y,latent_adj v] at he
  rw [duet_sub_left,he]
  unfold crossing
  change _ = _ + _ + (Film.apply (fun w => bridge a b d c l p.swap w ⊗ₖ (1 : CMatrix X))
    hp.reverse x).duet (latent M y)
  ring

end Target

end QuantumSwitch.Accuracy.Optimal.Precision
