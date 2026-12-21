import Accuracy.Optimal.Precision.Frozen

/-!
# A history-dependent effect on the just-released record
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

open Moments Shared

namespace Transcript

variable {M N : Register} {S T : Type} (e : T ≃ S × Release k)

def fresh (N : Register) (V : N → CMatrix (Release k)) : CMatrix (Release k × N) :=
  Matrix.of fun u v => if u.2 = v.2 then V u.2 u.1 v.1 else 0

theorem fresh_const (W : CMatrix (Release k)) :
    fresh N (fun _ => W) = W ⊗ₖ (1 : CMatrix N) := by
  ext ⟨a,m⟩ ⟨b,n⟩
  simp [fresh,Matrix.one_apply,mul_ite]

theorem fresh_back (I : ADevice k K M N) (U : M → CMatrix (Release k))
    (V : N → CMatrix (Release k))
    (h : ∀ r n f m, I (r,n) (f,m) ≠ 0 → V n = U m)
    (m n : M) :
    part (Iso.back I (fresh N V)) m n =
      part (Iso.back I (U m ⊗ₖ (1 : CMatrix N))) m n := by
  rw [← fresh_const]
  ext x y
  simp only [part,Matrix.of_apply,Iso.back,Matrix.mul_apply,Matrix.conjTranspose_apply,
    fresh,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases he : I j (x,m) = 0
  · simp [he]
  rw [h j.1 j.2 x m he]

/-- A tensor product of an old transcript matrix and a new single-record test. -/
def appear (Z : CMatrix S) (W : CMatrix (Release k)) : CMatrix T :=
  Iso.perm (Z ⊗ₖ W) e e

theorem appear_entry (Z : CMatrix S) (W : CMatrix (Release k)) (x y : T) :
    appear e Z W x y = Z (e x).1 (e y).1 * W (e x).2 (e y).2 := rfl

theorem control_appear (Y : Register) (Z : CMatrix S) (V : N → CMatrix (Release k)) :
    control Y (fun n => appear e Z (V n)) =
      Iso.perm (Z ⊗ₖ ((1 : CMatrix Y) ⊗ₖ fresh N V))
        (record e Y N) (record e Y N) := by
  ext ⟨s,x,m⟩ ⟨t,y,n⟩
  by_cases hx : x = y <;> by_cases hm : m = n <;>
    simp [control,appear_entry,Iso.perm,record,fresh,hx,hm,Matrix.one_apply]

variable {q : ℕ} (s : Fin q) (W : CMatrix (Release k)) (Z : CMatrix (Fin k))

def referee (m n : ℕ) : CMatrix (Transcript k m n) :=
  (1 : CMatrix (Tape k m)) ⊗ₖ ((1 : CMatrix (Tape k n)) ⊗ₖ Z)

theorem focusA_origin :
    focusA s W Z s.succ s.castSucc =
      appear (snocA k s.val s.val) (referee Z s.val s.val) W := by
  ext x y
  simp only [focusA,referee,appear_entry,snocA,Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply,held_next]
  ring!

theorem focusB_origin :
    focusB s W Z s.succ s.succ =
      appear (snocB k (s.val+1) s.val) (referee Z (s.val+1) s.val) W := by
  ext x y
  simp only [focusB,referee,appear_entry,snocB,Equiv.coe_fn_mk,
    Matrix.kroneckerMap_apply,held_next]
  ring!

end Transcript

end QuantumSwitch.Accuracy.Optimal.Precision
