import Accuracy.Optimal.Moments.Coordinates
import Accuracy.Optimal.Shared.CollectiveFirst

/-!
# Gaussian measurement on the direct sum of homogeneous degrees

Each label retains its own degree and multiplicity. A single random
matrix acts on all layers, so the same symbol occurs in the first
moment and the Laplace transform.
-/

open Matrix QIT MeasureTheory
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Layers
open Gaussian Shared

variable (L : Layers) {T : Type} [Fintype T] [DecidableEq T]

def measureRoot (T : Type) [Fintype T] [DecidableEq T] : CMatrix (L.Space T) :=
  L.diag fun i => invRoot (collectiveB T (L.degree i))

def measureIso (x : T × T → ℂ) : CMatrix (L.Space T) :=
  L.diag fun i => collectiveIso (L.degree i) x

def measureEffect (x : T × T → ℂ) : CMatrix (L.Space T) :=
  (L.measureIso x)ᴴ * L.measureIso x

theorem measureIso_raw (x : T × T → ℂ) :
    L.measureIso x = L.action (array x) * L.measureRoot T := by
  rw [measureRoot,action,diag_mul]
  rfl

theorem measureRoot_commute (A : CMatrix T) :
    Commute (L.measureRoot T) (L.action A) := by
  unfold Commute SemiconjBy
  rw [measureRoot,action,diag_mul,diag_mul]
  congr 1
  funext i
  exact (invRoot_commute (collectiveB_posDef T (L.degree i)).isUnit
    (collectiveB_commute _ A)).eq

theorem measureIso_intertwine (x : T × T → ℂ) (A : CMatrix T) :
    L.measureIso (entries (array x * A)) = L.measureIso x * L.action A := by
  rw [measureIso_raw,measureIso_raw,array_entries,← action_mul,Matrix.mul_assoc,
    ← (L.measureRoot_commute A).eq,← Matrix.mul_assoc]

theorem measureEffect_diag (x : T × T → ℂ) :
    L.measureEffect x = L.diag (fun i => collectiveEffect (L.degree i) x) := by
  rw [measureEffect,measureIso,diag_adjoint,diag_mul]
  rfl

theorem measureEffect_raw (x : T × T → ℂ) :
    L.measureEffect x = L.measureRoot T * L.action (collectiveK x) * L.measureRoot T := by
  rw [measureEffect_diag,measureRoot,action,diag_mul,diag_mul]
  congr 1
  funext i
  exact collectiveIso_gram _ _

theorem measureEffect_int : intMat (standard (T × T)) L.measureEffect := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  by_cases h : i = j
  · subst j
    simp only [measureEffect_diag,diag_same]
    exact collectiveIso_int _ _ _
  · simp only [measureEffect_diag,L.diag_ne _ h]
    exact integrable_zero _ _ _

theorem measure_isometry (T : Type) [Fintype T] [DecidableEq T] :
    meanMat (standard (T × T)) L.measureEffect = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases h : i = j
  · subst j
    have he := congrArg (fun A => A u v) (collectiveIso_isometry T (L.degree i))
    simpa only [meanMat_apply,measureEffect_diag,diag_same,collectiveEffect,Matrix.one_apply,
      Sigma.mk.injEq,heq_eq_eq,true_and] using he
  · simp [meanMat_apply,measureEffect_diag,L.diag_ne _ h,h]

theorem measureFirst_int (i j : T) :
    intMat (standard (T × T)) (fun x => collectiveK x j i • L.measureEffect x) := by
  rintro ⟨a,u⟩ ⟨b,v⟩
  by_cases h : a = b
  · subst b
    simp only [measureEffect_diag,Matrix.smul_apply,diag_same]
    exact collectiveFirst_int i j (L.degree a) u v
  · simp only [measureEffect_diag,Matrix.smul_apply,L.diag_ne _ h,smul_zero]
    exact integrable_zero _ _ _

theorem measureFirst (i j : T) :
    meanMat (standard (T × T)) (fun x => collectiveK x j i • L.measureEffect x) =
      ((Fintype.card T : ℂ) * delta j i) • (1 : CMatrix (L.Space T)) +
        L.gen (Matrix.single i j 1) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  by_cases h : a = b
  · subst b
    have he := congrArg (fun A => A u v) (collectiveFirst i j (L.degree a))
    simpa only [meanMat_apply,measureEffect_diag,Matrix.smul_apply,Matrix.add_apply,gen,
      diag_same,Matrix.one_apply,Sigma.mk.injEq,heq_eq_eq,true_and] using he
  · simp [meanMat_apply,measureEffect_diag,gen,L.diag_ne _ h,h]

theorem measureTilt_int {D : CMatrix T} (hd : D.PosDef) :
    intMat (standard (T × T))
      (fun x => Real.exp (tiltScore D x) • L.measureEffect x) := by
  rintro ⟨a,u⟩ ⟨b,v⟩
  by_cases h : a = b
  · subst b
    simp only [measureEffect_diag,Matrix.smul_apply,diag_same]
    exact collectiveTilt_int hd (L.degree a) u v
  · simp only [measureEffect_diag,Matrix.smul_apply,L.diag_ne _ h,smul_zero]
    exact integrable_zero _ _ _

theorem measureLaplace {D : CMatrix T} (hd : D.PosDef) :
    meanMat (standard (T × T)) (fun x => Real.exp (tiltScore D x) • L.measureEffect x) =
      (‖D.det‖⁻¹)^Fintype.card T • L.action D⁻¹ := by
  ext ⟨a,u⟩ ⟨b,v⟩
  by_cases h : a = b
  · subst b
    have he := congrArg (fun A => A u v) (collectiveLaplace hd (L.degree a))
    simpa only [meanMat_apply,measureEffect_diag,Matrix.smul_apply,action,diag_same,
      wordPower,power] using he
  · simp [meanMat_apply,measureEffect_diag,action,L.diag_ne _ h]

end QuantumSwitch.Accuracy.Optimal.Moments.Layers
