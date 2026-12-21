import Accuracy.Optimal.Precision.FullMarks

/-!
# Earlier private controls commute with arbitrary later insertions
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

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (r : Fin q) (M : Box k K)

abbrev insertA := (S.staged C a).insertA S.G S.O F r M
abbrev insertB := (S.staged C a).insertB S.G S.O F r M

theorem markAA (h : s < r) :
    S.markA C a c e s l m Z * S.insertA C a F r M =
      S.insertA C a F r M * S.markA C a c e s l m Z := by
  rw [markA,paid,show_left]
  exact (S.staged C a).realize_beforeA _ S.G S.O F r (by unfold atA; omega) M

theorem markAB (h : s ≤ r) :
    S.markA C a c e s l m Z * S.insertB C a F r M =
      S.insertB C a F r M * S.markA C a c e s l m Z := by
  rw [markA,paid,show_left]
  exact (S.staged C a).realize_beforeB _ S.G S.O F r (by unfold atA atB; omega) M

theorem markBA (h : s < r) :
    S.markB C a c e s l m Z * S.insertA C a F r M =
      S.insertA C a F r M * S.markB C a c e s l m Z := by
  rw [markB,paid,show_right]
  exact (S.staged C a).realize_beforeA _ S.G S.O F r (by unfold atA atB; omega) M

theorem markBB (h : s < r) :
    S.markB C a c e s l m Z * S.insertB C a F r M =
      S.insertB C a F r M * S.markB C a c e s l m Z := by
  rw [markB,paid,show_right]
  exact (S.staged C a).realize_beforeB _ S.G S.O F r (by unfold atB; omega) M

theorem rowAB (h : s ≤ r) :
    S.rowA C a c e s l * S.insertB C a F r M =
      S.insertB C a F r M * S.rowA C a c e s l := by
  simp only [rowA,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,
    S.markAB C a F c e s l _ _ r M h]

theorem rowBA (h : s < r) :
    S.rowB C a c e s l * S.insertA C a F r M =
      S.insertA C a F r M * S.rowB C a c e s l := by
  simp only [rowB,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,
    S.markBA C a F c e s l _ _ r M h]

theorem rowBB (h : s < r) :
    S.rowB C a c e s l * S.insertB C a F r M =
      S.insertB C a F r M * S.rowB C a c e s l := by
  simp only [rowB,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,
    S.markBB C a F c e s l _ _ r M h]

theorem row_defect (h : s ≤ r) :
    S.rowA C a c e s l * S.defect C a F c e r l =
      S.defect C a F c e r l * S.rowA C a c e s l := by
  have hu := S.rowAB C a F c e s l r (dB (U K) F c e l) h
  change S.rowA C a c e s l * S.deltaU C a F c e r l =
    S.deltaU C a F c e r l * S.rowA C a c e s l at hu
  rw [defect,Matrix.mul_sub,Matrix.sub_mul,hu,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul]
  refine congrArg₂ (· - ·) rfl (congrArg (_ • ·) (Finset.sum_congr rfl fun m _ => ?_))
  rw [← Matrix.mul_assoc,rowA_commute,Matrix.mul_assoc,Matrix.mul_assoc]
  exact congrArg (_ * ·) (S.rowAB C a F c e s l r (dB (World.B K) F c e m) h)

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
