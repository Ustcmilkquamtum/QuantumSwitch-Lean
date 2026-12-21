import Accuracy.Optimal.Precision.MatrixMotion

/-!
# Derivatives of the three visible answer inclusions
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

structure Lens (K : ℕ) where
  a : Tag K
  b : Bit
  s : Fin 4
  l : Label K

namespace Lens

variable (D : Lens K) (c d : Bit) (p : Pair k)

def image (w : World k K) := beam D.a D.b D.s (w D.l) c

def proj (w : World k K) := D.image c w * (D.image c w)ᴴ

def bridge (w : World k K) := D.image c w * columnUnit p * (D.image d w)ᴴ

theorem iso (w : World k K) : (D.image c w)ᴴ * D.image c w = 1 :=
  beam_iso _ _ _ _ _

theorem proj_adjoint (w : World k K) : (D.proj c w)ᴴ = D.proj c w := by
  simp [proj]

theorem proj_mul (w : World k K) : D.proj c w * D.proj c w = D.proj c w := by
  rw [proj,Matrix.mul_assoc,← Matrix.mul_assoc (D.image c w)ᴴ,iso,Matrix.one_mul]

theorem proj_cross (h : c ≠ d) (w : World k K) : D.proj c w * D.proj d w = 0 := by
  rw [proj,proj,Matrix.mul_assoc,← Matrix.mul_assoc (D.image c w)ᴴ]
  have he : (D.image c w)ᴴ * D.image d w = 0 := beam_group _ _ _ _ h
  rw [he,Matrix.zero_mul,Matrix.mul_zero]

theorem proj_disjoint (E : Lens K) (ha : D.a = E.a) (hb : D.b = E.b)
    (hs : D.s ≠ E.s) (w : World k K) : D.proj c w * E.proj d w = 0 := by
  have he : (D.image c w)ᴴ * E.image d w = 0 := by
    unfold image
    rw [ha,hb]
    exact beam_separate _ _ hs _ _ _ _
  rw [proj,proj,Matrix.mul_assoc,← Matrix.mul_assoc (D.image c w)ᴴ,
    he,Matrix.zero_mul,Matrix.mul_zero]

theorem col_adjoint : (columnUnit p)ᴴ = columnUnit p.swap := by
  ext i j
  simp [columnUnit,unitEntry,Prod.ext_iff,and_comm]

theorem bridge_adjoint (w : World k K) : (D.bridge c d p w)ᴴ = D.bridge d c p.swap w := by
  simp [bridge,col_adjoint,Matrix.mul_assoc]

theorem column_at (w : World k K) (y : WireOut k K) (i : Fin k) :
    (D.image d w * columnUnit p.swap) y i =
      if p.1 = i then D.image d w y p.2 else 0 := by
  simp [Matrix.mul_apply,columnUnit,unitEntry,Prod.ext_iff,ite_and]

variable [NeZero k]

theorem image_moving (h : c ≠ d) :
    Revolves D.l c d p (D.image c) 0 (fun w => D.image d w * columnUnit p.swap) := by
  intro y i
  simp only [column_at]
  simp only [Pi.zero_apply,Matrix.zero_apply,image,beam,Matrix.of_apply]
  by_cases hy : y.1 = D.b
  · simp only [ite_eq_left hy]
    apply (Motion.axis D.l c d p D.a D.s c i y.2).congr
    · intro w; simp [Ne.symm h]
    · intro w; simp
  · simp only [ite_eq_right hy,ite_self]
    exact Motion.const _ _ _ _ _

theorem image_still {l : Label K} (h : D.l ≠ l) :
    Revolves l c d p (D.image c) 0 0 := by
  intro y i
  refine Motion.still _ _ _ _ ?_ ?_
  · by_cases hy : y.1 = D.b
    · simp only [image,beam,Matrix.of_apply,ite_eq_left hy]; exact cont_axis _ _ _ _ _ _
    · simp only [image,beam,Matrix.of_apply,ite_eq_right hy]; exact continuous_const
  · intro w V; simp [image,update_of_ne h]

theorem proj_moving (h : c ≠ d) :
    Revolves D.l c d p (D.proj c) (fun w => -D.bridge c d p w) (D.bridge d c p.swap) := by
  have hu := D.image_moving c d p h
  refine (hu.mul hu.adjoint).congr ?_ ?_
  · intro w
    simp [bridge,col_adjoint,Matrix.mul_assoc]
  · intro w
    simp [bridge]

theorem proj_still {l : Label K} (h : D.l ≠ l) :
    Revolves l c d p (D.proj c) 0 0 := by
  have hu := D.image_still c d p h
  refine (hu.mul hu.adjoint).congr ?_ ?_ <;> intro w <;> simp

end Lens

end QuantumSwitch.Accuracy.Optimal.Precision
