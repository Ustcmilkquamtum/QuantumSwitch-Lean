import Accuracy.Optimal.Precision.Route

/-!
# The physical slot as a function of the A frame

The private apparatus acts only on the environment. Moving the visible
rotation to the exposed wire therefore gives the same slot entry for
every frame. The later circuit can be any isometry independent of this
frame and of the released record.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k K : ℕ}
open Moments

set_option synthInstance.maxSize 512

def onAnswer (s : Fin 4) (V : Basis k) : CMatrix (Data k) :=
  if s = 0 then V.val else 1

theorem frame_core (G : Geometry k) (O : Angles k K) (V : Basis k)
    (a : Tag K) (s : Fin 4) (i : Data k) (e : Raw k) (u : Code k K) :
    (∑ j, onAnswer s V i j * coreA G O 1 e (a,s,j) u) = coreA G O V e (a,s,i) u := by
  rcases u with ⟨b,r,c,x⟩
  have hr : r = 0 ∨ r = 1 := (show ∀ z : Bit, z = 0 ∨ z = 1 from by decide) r
  rcases hr with rfl | rfl
  · by_cases hs : s = 0
    · subst s
      simp [coreA_0, axis, embed]
    · simp [onAnswer, hs, Matrix.one_apply, ite_mul, coreA_0]
  · by_cases hs : s = 0
    · subst s
      simp only [coreA_1, onAnswer,ite_true,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : a = b
      · subst b
        simp [axis,embed,column,Matrix.one_apply,mul_ite,ite_mul]
        ring
      · simp [axis,embed,h]
    · simp [onAnswer,hs,Matrix.one_apply,coreA_1,axis,embed]

namespace Route

variable {X Y M N : Register} (W : Route k K X Y M N)

theorem frame_openA (G : Geometry k) (O : Angles k K) (V : Basis k)
    (r : Release k) (a : Tag K) (s : Fin 4) (n : N) (i : Data k) (x : X) :
    (∑ j, onAnswer s V i j * W.openA G O 1 (r,(a,s,n),j) x) =
      W.openA G O V (r,(a,s,n),i) x := by
  simp only [openA_entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← frame_core G O V a s i e u, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem apply_frame (G : Geometry k) (O : Angles k K) (V : Basis k)
    (r : Release k) (w : Rear k K N) (x : X) :
    (∑ v, (W.slot G O).frame V.val w v * (W.slot G O).pre (r,v) x) =
      W.openA G O V (r,w) x := by
  classical
  rcases w with ⟨⟨a,s,n⟩,i⟩
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (a,s,n)]
  · by_cases hs : s = 0 <;>
      simpa [Slot.frame,slot,onAnswer,hs] using W.frame_openA G O V r a s n i x
  · intro b _ hb
    simp [Slot.frame, Ne.symm hb]
  · simp

def execute (G : Geometry k) (O : Angles k K) (V : Basis k) :
    Matrix (Release k × Y) X ℂ :=
  Matrix.of fun y x => ∑ w, W.finish y.2 w * W.openA G O V (y.1,w) x

theorem eval_eq (G : Geometry k) (O : Angles k K) (V : Basis k) :
    (W.slot G O).eval V = W.execute G O V := by
  ext ⟨r,y⟩ x
  simp only [Slot.eval,execute,Matrix.of_apply,mul_assoc,← Finset.mul_sum,
    W.apply_frame]
end Route

end QuantumSwitch.Accuracy.Optimal.Precision
