import Accuracy.Optimal.Sectors.Calls

/-! # Polynomial continuation in the fresh B frame only -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

open Precision

set_option synthInstance.maxSize 32768
variable {K : ℕ}
namespace Second

variable (F : Frames k K) (g : CMatrix (Data k))

def screenB (u : Code k K) (i : Fin k) : Port k K → ℂ :=
  if u.2.1 = 0 then screen F.T F.VB 2 u i
  else embed u.1 2 fun j => g j (u.2.2.1,i)

def dark (e : Record k) : Matrix (Port k K) (Code k K) ℂ :=
  Matrix.of fun y u => bell k * ∑ i, screenB F g u i y * payloadB k K u i e

def core : Active k K :=
  Sum.elim
    (fun e => Matrix.of fun y u => Precision.coeff u.2.1 * dark F g e y u)
    (fun _ => Matrix.of fun y u => bell 2 * bright F u y)

theorem screen_basis (V : Basis k) (u : Code k K) (i : Fin k) :
    screenB F V.val u i = screen F.T V 2 u i := by
  by_cases h : u.2.1 = 0 <;> simp [screenB,h,screen,stage,Precision.axis]
  rfl

theorem core_basis (V : Basis k) : core F V.val = coreB {F with VB := V} := by
  have he : dark F V.val = darkB {F with VB := V} := by
    funext e
    ext y u
    simp [dark,darkB,emission,screen_basis]
  rw [core,he]
  rfl

theorem poly_screen (u : Code k K) (i : Fin k) (y : Port k K) :
    Algebraic (fun V => screenB F V u i y) := by
  unfold screenB
  split
  · exact Algebraic.const _
  unfold embed
  split
  · exact Algebraic.entry _ _
  exact Algebraic.const _

theorem poly_core (r : Raw k) (y : Port k K) (u : Code k K) :
    Algebraic (fun V => core F V r y u) := by
  cases r with
  | inr r => exact Algebraic.const _
  | inl r =>
    simp only [core,Sum.elim_inl,Matrix.of_apply,dark]
    exact (Algebraic.const _).mul ((Algebraic.const _).mul (Algebraic.sum _
      fun i => (poly_screen F u i y).mul (Algebraic.const _)))

variable [NeZero k] [NeZero K]

def box := install (core F g) 1

theorem box_basis (V : Basis k) : box F V.val = boxB {F with VB := V} := by
  rw [box,core_basis,boxB]

theorem poly_box (r : Env k K) (y x : Port k K) :
    Algebraic (fun V => box F V r y x) := by
  simp only [box,install,Matrix.mul_one,Matrix.mul_apply]
  exact Algebraic.sum _ fun i => (poly_core F _ _ i).mul (Algebraic.const _)

end Second

end QuantumSwitch.Accuracy.Optimal.Sectors
