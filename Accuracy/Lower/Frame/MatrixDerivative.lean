import QuantumSwitch.Gaussian.WirtingerBasic
import Accuracy.Lower.Frame.KernelProjection

/-!
# Entrywise calculus for rectangular matrices

Regularity at a point suffices. In particular no regularized inverse is
needed outside the full-row-rank open set.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT Gaussian

variable {I U V W : Type} [Fintype I] {x : I → ℂ}
  {F : (I → ℂ) → Matrix U V ℂ} {G : (I → ℂ) → Matrix V W ℂ}

def EntryRegular (F : (I → ℂ) → Matrix U V ℂ) (x : I → ℂ) : Prop :=
  ∀ a b, ContDiffAt ℝ 1 (fun y => F y a b) x

theorem EntryRegular.const (M : Matrix U V ℂ) (x : I → ℂ) :
    EntryRegular (fun _ => M) x := fun _ _ => contDiffAt_const

theorem EntryRegular.sub {D : (I → ℂ) → Matrix U V ℂ}
    (hf : EntryRegular F x) (hd : EntryRegular D x) :
    EntryRegular (fun y => F y - D y) x :=
  fun a b => (hf a b).sub (hd a b)

theorem EntryRegular.mul [Fintype V] (hf : EntryRegular F x) (hg : EntryRegular G x) :
    EntryRegular (fun y => F y * G y) x := by
  intro a b
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun i _ => (hf a i).mul (hg i b)

theorem EntryRegular.det [Fintype U] [DecidableEq U]
    {A : (I → ℂ) → CMatrix U} (ha : EntryRegular A x) :
    ContDiffAt ℝ 1 (fun y => (A y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun i _ => ha (σ i) i)

theorem EntryRegular.inv [Fintype U] [DecidableEq U]
    {A : (I → ℂ) → CMatrix U} (ha : EntryRegular A x) (hx : IsUnit (A x).det) :
    EntryRegular (fun y => (A y)⁻¹) x := by
  intro a b
  have hd : EntryRegular (fun y => (A y).updateRow b (Pi.single a 1)) x := by
    intro i j
    by_cases hi : i = b
    · subst i
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hi]
      exact ha i j
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply,
    Ring.inverse_eq_inv]
  exact (ha.det.inv hx.ne_zero).mul hd.det

variable [DecidableEq I]

def matWir (i : I) (F : (I → ℂ) → Matrix U V ℂ) (x : I → ℂ) : Matrix U V ℂ :=
  Matrix.of fun a b => wir i (fun y => F y a b) x

omit [Fintype I] in
theorem matWir_const (i : I) (M : Matrix U V ℂ) (x : I → ℂ) :
    matWir i (fun _ => M) x = 0 := by
  ext a b
  simp [matWir]

omit [Fintype I] in
theorem matWir_congr (i : I) {D : (I → ℂ) → Matrix U V ℂ}
    (he : F =ᶠ[nhds x] D) : matWir i F x = matWir i D x := by
  ext a b
  exact wir_congr i (he.mono (fun _ h => congrArg (fun M => M a b) h))

theorem matWir_sub (i : I) {D : (I → ℂ) → Matrix U V ℂ}
    (hf : EntryRegular F x) (hd : EntryRegular D x) :
    matWir i (fun y => F y - D y) x = matWir i F x - matWir i D x := by
  ext a b
  exact wir_sub i ((hf a b).differentiableAt (by simp))
    ((hd a b).differentiableAt (by simp))

theorem matWir_mul [Fintype V] (i : I) (hf : EntryRegular F x) (hg : EntryRegular G x) :
    matWir i (fun y => F y * G y) x = matWir i F x * G x + F x * matWir i G x := by
  ext a b
  simp only [matWir,Matrix.of_apply,Matrix.mul_apply,Matrix.add_apply]
  rw [← Finset.sum_add_distrib,
    wir_sum i _ (F := fun j y => F y a j * G y j b)
      (fun j _ => ((hf a j).mul (hg j b)).differentiableAt (by simp))]
  exact Finset.sum_congr rfl (fun j _ =>
    wir_mul i ((hf a j).differentiableAt (by simp)) ((hg j b).differentiableAt (by simp)))

end QuantumSwitch.Accuracy.Lower.Frame
