import Accuracy.Optimal.Precision.Lens

/-!
# Projections to both correct output ranges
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

open World

namespace Target

variable (a : Tag K) (b c d : Bit) (l : Label K) (p : Pair k)

def top : Lens K := ⟨a,0,3,U K⟩
def side : Lens K := ⟨a,0,2,B K⟩
def back : Lens K := ⟨a,1,0,A K⟩

def proj (w : World k K) :=
  if b = 0 then (top a).proj c w + (side a).proj c w else (back a).proj c w

def bridge (w : World k K) :=
  if b = 0 then
    if l = U K then (top a).bridge c d p w else
    if l = B K then (side a).bridge c d p w else 0
  else if l = A K then (back a).bridge c d p w else 0

theorem proj_adjoint (w : World k K) : (proj a b c w)ᴴ = proj a b c w := by
  unfold proj
  split <;> simp [Lens.proj_adjoint]

theorem proj_mul (w : World k K) : proj a b c w * proj a b c w = proj a b c w := by
  unfold proj
  split
  · rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Lens.proj_mul,Lens.proj_mul,
      Lens.proj_disjoint (top a) _ _ (side a) rfl rfl (by simp [top,side]),
      Lens.proj_disjoint (side a) _ _ (top a) rfl rfl (by simp [top,side]),add_zero,zero_add]
  · exact Lens.proj_mul _ _ _

theorem proj_zero (h : c ≠ d) (w : World k K) : proj a b c w * proj a b d w = 0 := by
  unfold proj
  split
  · rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Lens.proj_cross _ _ _ h,
      Lens.proj_cross _ _ _ h,Lens.proj_disjoint (top a) _ _ (side a) rfl rfl (by simp [top,side]),
      Lens.proj_disjoint (side a) _ _ (top a) rfl rfl (by simp [top,side]),zero_add,zero_add]
  · exact Lens.proj_cross _ _ _ h _

variable [NeZero k]

theorem revolving (h : c ≠ d) :
    Revolves l c d p (proj a b c) (fun w => -bridge a b c d l p w)
      (bridge a b d c l p.swap) := by
  unfold proj bridge
  by_cases hb : b = 0
  · by_cases hu : l = U K
    · subst l
      have ht := ((top a).proj_moving c d p h).add
        ((side a).proj_still c d p (l := U K) (by simp [side,B,U]))
      simpa [hb,show (top a).l = U K by rfl] using! ht
    · by_cases hs : l = B K
      · subst l
        have ht := ((top a).proj_still c d p (l := B K) (by simp [top,B,U])).add
          ((side a).proj_moving c d p h)
        simpa [hb,hu,show (side a).l = B K by rfl] using! ht
      · have ht := ((top a).proj_still c d p (l := l) (Ne.symm hu)).add
          ((side a).proj_still c d p (l := l) (Ne.symm hs))
        simpa [hb,hu,hs] using! ht
  · by_cases ha : l = A K
    · subst l
      simpa [hb,show (back a).l = A K by rfl] using
        (back a).proj_moving c d p h
    · simpa [hb,ha] using! (back a).proj_still c d p (l := l) (Ne.symm ha)

theorem cont (i j : WireOut k K) : Continuous (fun w : World k K => proj a b c w i j) := by
  have hu : ∃ d : Bit, c ≠ d := by fin_cases c <;> decide
  obtain ⟨d,hd⟩ := hu
  exact (revolving a b c d (U K) ((0,0) : Pair k) hd).value _ _

end Target

end QuantumSwitch.Accuracy.Optimal.Precision
