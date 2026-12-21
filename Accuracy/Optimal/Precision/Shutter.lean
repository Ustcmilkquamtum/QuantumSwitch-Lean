import Accuracy.Optimal.Precision.Helper

/-!
# An isolated A release, or an untouched private spectator

A selected test sends its record to the tape and a constant to the
private register. An unselected test stores the full record outside
the tape. The two choices differ only by a basis isometry.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments Shared Gaussian
open scoped MatrixOrder ComplexOrder Kronecker

namespace BasisMap
variable {X Y : Type} [DecidableEq Y] [Fintype Y]

def send (f : X → Y) : Matrix Y X ℂ := Matrix.of fun y x => if y = f x then 1 else 0

theorem entry (f : X → Y) (U : CMatrix Y) (x z : X) :
    Iso.back (send f) U x z = U (f x) (f z) := by
  simp [Iso.back,send,Matrix.mul_apply,apply_ite star,ite_mul,mul_ite]

theorem iso [DecidableEq X] {f : X → Y} (h : Function.Injective f) :
    (send f)ᴴ * send f = 1 := by
  rw [← Iso.back_identity]
  ext x y
  simp only [entry, Matrix.one_apply,h.eq_iff]

end BasisMap

def blank (k : ℕ) (X : Type) [DecidableEq X] : Matrix (Release k × X) X ℂ :=
  BasisMap.send (fun x => (none,x))

theorem blank_back {X : Type} [Fintype X] [DecidableEq X] (R : CMatrix (Release k))
    (B : CMatrix X) : Iso.back (blank k X) (R ⊗ₖ B) = R none none • B := by
  ext x y
  rw [blank,BasisMap.entry]
  rfl

def routeTest (chosen : Bool) (r : Record k) : Release k × Raw k :=
  if chosen then (some r,.inr ()) else (none,.inl r)

def shutter (k : ℕ) (chosen : Bool) : Matrix (Release k × Raw k) (Record k) ℂ :=
  BasisMap.send (routeTest chosen)

theorem shutter_iso (k : ℕ) (chosen : Bool) :
    (shutter k chosen)ᴴ * shutter k chosen = 1 := by
  apply BasisMap.iso
  intro x y
  cases chosen <;> simp [routeTest]

theorem shutter_kept (R : CMatrix (Release k)) :
    Iso.back (shutter k true) (R ⊗ₖ (1 : CMatrix (Raw k))) =
      R.submatrix some some := by
  ext x y
  rw [shutter,BasisMap.entry]
  simp [routeTest]

theorem shutter_hidden (R : CMatrix (Release k)) :
    Iso.back (shutter k false) (R ⊗ₖ (1 : CMatrix (Raw k))) =
      R none none • (1 : CMatrix (Record k)) := by
  ext x y
  rw [shutter,BasisMap.entry]
  simp [routeTest,Matrix.one_apply]

def axisEffect (u : Axes k) : CMatrix (Record k) :=
  groups fun c => ray (u.dir c) ⊗ₖ (1 : CMatrix (Fin k))

theorem axisEffect_some (u : Axes k) :
    u.select.submatrix some some = axisEffect u := by
  ext ⟨c,x,i⟩ ⟨e,y,j⟩
  rw [Axes.select_eq,Matrix.submatrix_apply,Matrix.mul_apply]
  simp [Axes.some_apply,apply_ite star,ite_mul,axisEffect,groups,ray,Matrix.one_apply,
    mul_ite,ite_and]
  by_cases h : c = e
  · subst e
    rfl
  · simp [h]

theorem axisEffect_none (u : Axes k) : u.select none none = 0 := by
  simp [Axes.select_eq,Matrix.mul_apply]

def crossEffect (u : Axes k) (i j : Data k) : CMatrix (Pair k) :=
  Matrix.of fun x y => (if x.2 = i.2 then u.dir i.1 x.1 else 0) *
    conj (if y.2 = j.2 then u.dir j.1 y.1 else 0)

theorem crossEffect_some (u : Axes k) (i j : Data k) :
    (u.unitOp i j).submatrix some some = move i.1 j.1 (crossEffect u i j) := by
  ext ⟨c,x,a⟩ ⟨e,y,b⟩
  rcases i with ⟨c',r⟩
  rcases j with ⟨e',s⟩
  by_cases hc : c = c' <;> by_cases he : e = e' <;>
    simp [Axes.unitOp_entry,move,crossEffect,hc,he]

theorem crossEffect_none (u : Axes k) (i j : Data k) : u.unitOp i j none none = 0 := by
  simp [Axes.unitOp_entry]

theorem shutter_tilt (u : Axes k) (η : ℝ) (chosen : Bool) :
    Iso.back (shutter k chosen)
      (((1 : CMatrix (Release k)) + η • u.select) ⊗ₖ (1 : CMatrix (Raw k))) =
      if chosen then 1 + η • axisEffect u else 1 := by
  cases chosen
  · simp [shutter_hidden,axisEffect_none]
  · rw [shutter_kept]
    ext x y
    have h := congrArg (fun M => M x y) (axisEffect_some u)
    simp only [Matrix.submatrix_apply] at h
    simp [Matrix.one_apply,h]

theorem shutter_cross (u : Axes k) (i j : Data k) (chosen : Bool) :
    Iso.back (shutter k chosen)
      (u.unitOp i j ⊗ₖ (1 : CMatrix (Raw k))) =
      if chosen then move i.1 j.1 (crossEffect u i j) else 0 := by
  cases chosen
  · simp [shutter_hidden,crossEffect_none]
  · simp [shutter_kept,crossEffect_some]

end QuantumSwitch.Accuracy.Optimal.Precision
