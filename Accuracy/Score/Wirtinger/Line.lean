import Accuracy.Score.Wirtinger.Ideal

/-!
# Restriction of the physical derivative to one complex line

Version of the matrix jet calculus with one fixed direction. It applies
to rectangular coefficient arrays as well as density matrices.
-/

open Matrix QIT QuantumSwitch.Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Score.Wirtinger

variable {I : Type} [Fintype I] [DecidableEq I] {K V : CMatrix I}

def step (V : CMatrix I) : Raw Unit →L[ℝ] CMatrix I :=
  (σ Unit) • ((ContinuousLinearMap.proj ((),())).smulRight V)

def line (K V : CMatrix I) (x : Raw Unit) := K + step V x

omit [Fintype I] [DecidableEq I] in
@[simp] theorem line_zero (K V : CMatrix I) : line K V 0 = K := by
  simp [line]

theorem line_diff (K V : CMatrix I) :
    HasFDerivAt (line K V) (step V) 0 := (step V).hasFDerivAt.const_add _

omit [Fintype I] [DecidableEq I] in
theorem step_entry (V : CMatrix I) (z : ℂ) :
    step V (Pi.single ((),()) z) = (σ Unit) • (z • V) := by
  simp [step]

omit [Fintype I] [DecidableEq I] in
theorem line_jet (K V : CMatrix I) :
    Jet 0 (line K V) (fun _ _ => V) := by
  have hstep : (step V : Raw Unit → CMatrix I) = fun x => scaled x () () • V := by
    funext x
    ext a b
    simp [step, scaled, array, Complex.real_smul, mul_assoc]
  have h : Jet 0 (fun x : Raw Unit => scaled x () () • V) (fun _ _ => V) := by
    constructor
    · intro a b
      exact ((Jet.raw 0).smooth () ()).mul contDiff_const
    · intro i j a b
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [wir_mul _ (((Jet.raw 0).smooth () ()).differentiable (by simp) _) (differentiableAt_const _),
        (Jet.raw 0).diff]
      simp
  unfold line
  rw [hstep]
  simpa only [zero_add] using (Jet.const 0 K).add h

omit [Fintype I] [DecidableEq I] in
theorem line_adjoint_jet (K V : CMatrix I) :
    Jet 0 (fun x => (line K V x)ᴴ) (fun _ _ => 0) := by
  have he : (fun x => (line K V x)ᴴ) =
      (fun x : Raw Unit => Kᴴ + ((scaled x)ᴴ () ()) • Vᴴ) := by
    funext x
    ext a b
    simp [line, step, scaled, array, Complex.real_smul, mul_assoc]
  have h : Jet 0 (fun x : Raw Unit => (scaled x)ᴴ () () • Vᴴ) (fun _ _ => 0) := by
    constructor
    · intro a b
      exact ((Jet.rawAdjoint 0).smooth () ()).mul contDiff_const
    · intro i j a b
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [wir_mul _ (((Jet.rawAdjoint 0).smooth () ()).differentiable (by simp) _)
        (differentiableAt_const _), (Jet.rawAdjoint 0).diff]
      simp
  rw [he]
  simpa only [zero_add] using (Jet.const 0 Kᴴ).add h

theorem line_D {f : CMatrix I → CMatrix I} {B : CMatrix I}
    (hf : DifferentiableAt ℝ f K) (h : Jet 0 (f ∘ line K V) (fun _ _ => B)) : D f K V = B := by
  ext i j
  have hf' : DifferentiableAt ℝ f (line K V 0) := by simpa
  have h₀ := (entry i j).hasFDerivAt.comp (0 : Raw Unit)
    (hf'.hasFDerivAt.comp _ (line_diff K V))
  have he : wir ((),()) (entry i j ∘ f ∘ line K V) 0 = (σ Unit : ℂ) * B i j :=
    h.diff () () i j
  rw [wir, h₀.fderiv] at he
  simp only [ContinuousLinearMap.comp_apply, line_zero, step_entry, one_smul, map_smul,
    entry_apply, Complex.real_smul] at he
  rw [D_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (σ_pos Unit).ne')
  rw [← he]
  ring

end QuantumSwitch.Accuracy.Score.Wirtinger
