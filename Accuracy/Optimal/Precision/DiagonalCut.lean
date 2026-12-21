import Accuracy.Optimal.Precision.DiagonalTrace

/-!
# Restricting the link change to the input cut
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

namespace Filtration

variable {X : Type} [Fintype X] {F : Filtration X} {t : ℕ}

theorem Past.sandwich {u v : X → ℂ} (hu : F.Past t u) (hv : F.Past t v) (M : CMatrix X) :
    overlap u (M *ᵥ v) = overlap u ((F.cut t * M * F.cut t) *ᵥ v) := by
  unfold Past at *
  rw [← Matrix.mulVec_mulVec,hv,← Matrix.mulVec_mulVec,adjoint_pair (F.cut t),F.self,hu]

end Filtration

open Moments Transcript World PhysicalPlan

namespace Setting

variable {q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
    (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K)
    (c e : Bit) (s : Fin q) (l m : Pair k) (Z : CMatrix (Fin k))

variable (t : Fin q) (g : Pair k)

abbrev planted :=
  (S.staged C a).liveControl
    ((S.staged C a).rightOp (S.remembered C a) 0 1 t l g (columnUnit g)) t.succ

def mixedB :=
  S.planted C a l t g * (S.staged C a).second (fixedB S.G S.O F 0 1 m) t

theorem charge_mixed :
    ((S.staged C a).second (boxB F) t)ᴴ * S.mixedB C a F l m t g =
      ∑ b, diagonalCoef S.G S.O l m b • S.localB C a t g b := by
  rw [mixedB,← Matrix.mul_assoc,planted,right_cross]
  change referee (columnUnit g) (t.val+1) t.val ⊗ₖ
    S.traceB C a 0 1 t l g (boxB F) (fixedB S.G S.O F 0 1 m) = _
  rw [traceB_fixed]
  ext x y
  simp only [localB,Matrix.sum_apply,Matrix.smul_apply,Matrix.kroneckerMap_apply,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem insert_mixed :
    S.markB C a 0 1 t l g (columnUnit g) * S.deltaLast C a F 0 1 t m =
      ((S.law C a F).siteB t).insert (S.mixedB C a F l m t g) := by
  rw [markB,paid,show_right]
  let L := S.staged C a
  let H := L.rightOp (S.remembered C a) 0 1 t l g (columnUnit g)
  have hc := (L.spectator H S.G S.O F).through t.succ
    (by rw [Fin.val_succ]; unfold atB; omega)
  exact ((S.law C a F).siteB t).insert_commute hc.direct
    (L.second (fixedB S.G S.O F 0 1 m) t)

theorem cut_mixed :
    (S.law C a F).filtration.cut (atB t) *
      (S.markB C a 0 1 t l g (columnUnit g) * S.deltaLast C a F 0 1 t m) *
      (S.law C a F).filtration.cut (atB t) =
      ∑ b, diagonalCoef S.G S.O l m b • S.rebate C a F t g b := by
  rw [insert_mixed]
  refine (((S.law C a F).siteB t).pull _).trans ?_
  let L := S.retainB C a F t
  let W := fun D : CMatrix ((S.staged C a).mid t) =>
    L * D * Lᴴ
  refine (congrArg W (S.charge_mixed C a F l m t g)).trans ?_
  simp only [W,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem overlap_mixed {u v : S.Evidence C a → ℂ}
    (hu : (S.law C a F).filtration.Past (atB t) u)
    (hv : (S.law C a F).filtration.Past (atB t) v) :
    overlap u (S.markB C a 0 1 t l g (columnUnit g) *ᵥ
      (S.deltaLast C a F 0 1 t m *ᵥ v)) =
      ∑ b, diagonalCoef S.G S.O l m b * overlap u (S.rebate C a F t g b *ᵥ v) := by
  rw [Matrix.mulVec_mulVec,hu.sandwich hv,cut_mixed]
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,overlap_sum_right,overlap_smul_right]

end Setting

end QuantumSwitch.Accuracy.Optimal.Precision
