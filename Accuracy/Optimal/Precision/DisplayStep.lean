import Accuracy.Optimal.Precision.Display

/-!
# Spectator identities at one private emission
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

open Moments

variable {R : ℕ}

namespace Epoch

variable (E : Epoch k K) (G : E.Flow R)

theorem step_equal (r : Release k) (i : E.Head) (x : (G i.2).Item)
    (m : ((G i.2).next x.1).bundle R) (e : Raw k) (n : (E.bank i.2).bundle R) :
    E.step G (r,⟨⟨i,x⟩,m⟩) ((i.1,e),⟨i.2,n⟩) = (G i.2).merge (r,⟨x,m⟩) (e,n) := by
  change (Matrix.blockDiagonal' (fun j : E.Head => (G j.2).merge))
    ⟨i,r,⟨x,m⟩⟩ ⟨i,e,n⟩ = _
  rw [Matrix.blockDiagonal'_apply_eq]

theorem step_off (r : Release k) (i j : E.Head) (x : (G i.2).Item)
    (m : ((G i.2).next x.1).bundle R) (e : Raw k) (n : (E.bank j.2).bundle R)
    (h : i ≠ j) : E.step G (r,⟨⟨i,x⟩,m⟩) ((j.1,e),⟨j.2,n⟩) = 0 :=
  Matrix.blockDiagonal'_apply_ne (fun a : E.Head => (G a.2).merge)
    (r,⟨x,m⟩) (e,n) h

namespace Display

variable {Y : Type} [DecidableEq Y] {E F : Epoch k K} {G : E.Flow R} {H : F.Flow R}
    (d : Display Y E F) (h : d.Agrees G H)

omit [DecidableEq Y] in
theorem advance_state (y : Y) (i : E.Head) (x : (G i.2).Item)
    (m : ((G i.2).next x.1).bundle R) :
    (d.advance h).showState R (y,⟨⟨i,x⟩,m⟩) =
      ⟨⟨d.head (y,i),(h y i.2).item x⟩,
        Bank.identify R ((h y i.2).bank_next x) m⟩ := rfl

theorem step (r : Release k) (u : (E.advance G).state R) (v : E.state R)
    (e : Env k K) (y z : Y) :
    F.step H (r,(d.advance h).showState R (y,u)) (e,d.showState R (z,v)) =
      if y = z then E.step G (r,u) (e,v) else 0 := by
  rcases u with ⟨⟨i,x⟩,m⟩
  rcases v with ⟨j,n⟩
  rcases e with ⟨f,e⟩
  rw [advance_state,showState_value]
  by_cases hy : y = z
  · subst z
    rw [ite_eq_left (rfl : y = y)]
    by_cases hi : i = (f,j)
    · subst i
      refine (F.step_equal H r (d.head (y,(f,j))) _ _ e _).trans ?_
      exact ((h y j).merge r x m e n).trans (E.step_equal G r (f,j) x m e n).symm
    · rw [E.step_off G r i (f,j) x m e n hi]
      exact F.step_off H r (d.head (y,i)) (d.head (y,(f,j))) _ _ e _
        (fun h' => hi (congrArg Prod.snd (d.head.injective h')))
  · rw [ite_eq_right hy]
    exact F.step_off H r (d.head (y,i)) (d.head (z,(f,j))) _ _ e _
      (fun h' => hy (congrArg Prod.fst (d.head.injective h')))

end Display
end Epoch

end QuantumSwitch.Accuracy.Optimal.Precision
