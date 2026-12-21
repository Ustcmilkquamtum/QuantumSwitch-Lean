import Accuracy.Optimal.Precision.DirectedRows
import Accuracy.Optimal.Precision.SectionWatch

/-! # The observed chain with an identity terminal decoder -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ} [NeZero k] [NeZero K]

open Shared Shared.ColumnSite
namespace Setting
variable (S : Setting k K q R) (C : Circuit k K (2*q)) (a : Tag K)

abbrev SeeAll := (S.campaign a).outside C (Register.of (External k K))

def identifyRest : S.Rest C a ≃ S.SeeAll C a where
  toFun u := (u.2.1,u.2.2.1,u.1,u.2.2.2)
  invFun u := (u.2.2.1,u.1,u.2.1,u.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def regroup : Matrix (S.Rest C a) (S.SeeAll C a) ℂ :=
  Iso.perm 1 (S.identifyRest C a) (Equiv.refl _)

theorem regroup_bound : Bound 1 (S.regroup C a) :=
  iso_bound (Iso.perm_iso (by simp) _ _)

def takeOut : (S.Evidence C a → ℂ) →ₗ[ℂ] (Tape k q × S.Rest C a → ℂ) where
  toFun v := v ∘ (S.dropTape C a).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (p : Trial K) (w : World k K)

def fixedField (V : Basis k) :=
  S.takeOut C a (((S.capture C a).wave S.G S.O p).field (Function.update w (World.A K) V))

omit [NeZero k] [NeZero K] in
theorem insertA_frame (V : Basis k) :
    World.frames (Function.update w (World.A K) V) = {World.frames w with VA := V} := by
  simp [World.frames,World.A,Function.update_of_ne,show (1:Bit) ≠ 0 by decide]

def allField := (S.campaign a).watched C (S.start a) S.G S.O (World.frames w) p
  (Z := Register.of (External k K)) 1

theorem allField_regular (y : Tape k q × S.SeeAll C a) :
    Haar.Regular (fun V => S.allField C a p w V y) := by
  obtain ⟨M⟩ := experiment_of_comb C
  let P := S.campaign a
  let D := P.split M.deck S.G S.O (World.frames w) (M.start P (S.start a) p)
  rw [allField,Recording.watched_eq _ _ _ _ _ _ _ M]
  simp only [Matrix.mulVec,dotProduct]
  exact Haar.Regular.sum _ fun i _ =>
    (Haar.Regular.const _).mul (Readout.regular_run D i)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
