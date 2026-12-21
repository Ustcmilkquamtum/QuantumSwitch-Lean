import Accuracy.Optimal.Precision.RollControl

/-!
# Closing a history-controlled mark after the last query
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

open Moments Transcript

namespace Transcript

theorem control_natural {S X Y M : Type} [Fintype S] [DecidableEq S]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype M] [DecidableEq M]
    (U : M → CMatrix S) (W : Matrix Y X ℂ) :
    control Y U * ((1 : CMatrix S) ⊗ₖ (W ⊗ₖ (1 : CMatrix M))) =
      ((1 : CMatrix S) ⊗ₖ (W ⊗ₖ (1 : CMatrix M))) * control X U := by
  ext ⟨s,y,m⟩ ⟨t,x,n⟩
  rw [control_left,control_right]
  by_cases h : m = n
  · subst n
    simp [Matrix.one_apply,mul_ite,mul_comm]
  · simp [Matrix.one_apply,h]

end Transcript

namespace PhysicalPlan

variable {q : ℕ} {C : Circuit k K (2*q)} {P : Recording k K q} {d : P.live 0}
    (L : PhysicalPlan C P d)
    (U : L.tapes.End → CMatrix (Transcript k q q))

def showControl : CMatrix (Final C P) :=
  Iso.perm (control (C.env × WireOut k K) U) L.terminal L.terminal

theorem showControl_star :
    (L.showControl U)ᴴ = L.showControl (fun m => (U m)ᴴ) := by
  change Iso.perm ((control (C.env × WireOut k K) U)ᴴ) L.terminal L.terminal = _
  rw [control_star]
  rfl

theorem showControl_mul (V : L.tapes.End → CMatrix (Transcript k q q)) :
    L.showControl U * L.showControl V = L.showControl (fun m => U m * V m) := by
  rw [showControl,showControl,Iso.perm_mul,control_mul]
  rfl

theorem show_close :
    L.showControl U * L.close = L.close * (control (L.deck.live (Fin.last q)) U : CMatrix (L.live (Fin.last q))) := by
  rw [showControl,close,Iso.perm_mul,control_natural]
  exact (Iso.perm_mul ((1 : CMatrix (Transcript k q q)) ⊗ₖ
    (Iso.expose L.deck.last ⊗ₖ (1 : CMatrix L.tapes.End)))
    (control (L.deck.live (Fin.last q)) U) L.terminal (Equiv.refl _) (Equiv.refl _)).symm

theorem close_carries : Carries (L.showControl U)
    (control (L.deck.live (Fin.last q)) U) L.close := by
  refine ⟨L.show_close U,?_⟩
  rw [showControl_star,control_star]
  exact L.show_close _

end PhysicalPlan

end QuantumSwitch.Accuracy.Optimal.Precision
