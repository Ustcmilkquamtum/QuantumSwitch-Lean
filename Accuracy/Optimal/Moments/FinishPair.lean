import Accuracy.Optimal.Moments.FinishD
import Accuracy.Optimal.Moments.FinishC
import Accuracy.Optimal.Moments.FrameLaws

/-! # A complete update for every power of the matched generator -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

variable {k n q m : ℕ} [NeZero k] {X Y Z : Register} {L : Layers}
  {a : L.Rows (Data k)} {u : Axes k} {ℓ A r : ℝ}

namespace Slot
variable (S : Slot k X Y) (u : Axes k) {f : S.InputFn n} {v : Packed L k n S.FrontReg}

omit [NeZero k] in
theorem fresh_expand (c e : Bit) :
    S.freshBoth u c e f = ∑ i, ∑ j, memory (Y := S.FrontReg) (u.markStep S.Wire c e i j)
      (memory (Y := S.FrontReg) (S.visible c e i j) f) := by
  rw [freshBoth,bell_sum,memory_sum (Y := S.FrontReg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [memory_sum (Y := S.FrontReg)]
  exact Finset.sum_congr rfl fun j _ => memory_mul (Y := S.FrontReg) _ _ _

theorem finish_pair (h : Tracks a f v) (c e : Bit) :
    wave u c e (S.finish f) = S.finish (S.pairExtend u c e f) := by
  have he (i j : Fin k) :
      recordAction ((u.rep (n+1)).unit (c,i) (e,j))
        (derivative (c,i) (e,j) (S.finish f)) =
      S.finish (recordAction ((u.rep n).unit (c,i) (e,j)) (derivative (c,i) (e,j) f) +
        (memory (Y := S.FrontReg) (S.visible c e i j)
          (recordAction ((u.rep n).unit (c,i) (e,j)) f) +
        (memory (Y := S.FrontReg) (u.markStep S.Wire c e i j) (derivative (c,i) (e,j) f) +
        memory (Y := S.FrontReg) (u.markStep S.Wire c e i j)
          (memory (Y := S.FrontReg) (S.visible c e i j) f)))) := by
    rw [S.finish_derivative h,S.finish_gen,record_add,memory_add,record_memory,add_assoc]
  rw [wave]
  simp_rw [he,← S.finish_sum]
  rw [pairExtend,wave,oldNew,newOld,fresh_expand]
  simp only [Finset.sum_add_distrib]

theorem finish_signal (h : Tracks a f v) (c e : Bit) (z : ℂ) :
    signal u c e z (S.finish f) = S.finish (S.advanceOp u c e z f) := by
  rw [signal,S.finish_pair u h,S.finish_pair u h,advanceOp,finish_add,finish_scale,finish_scale]

theorem finish_iterate (h : Tracks a f v) (c e : Bit) (z : ℂ) (m : ℕ) :
    (signal u c e z)^[m] (S.finish f) = S.finish ((S.advanceOp u c e z)^[m] f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he := h.power (P := S.nextOp u (mix u L n) c e z)
      (G := S.advanceOp u c e z) (fun {_ _} g => track_advance u g c e z) m
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,S.finish_signal u he]

theorem finish_quality (h : Tracks a f v) (hL : S.Isometric) (c e : Bit) (z : ℂ) (m : ℕ) :
    quality u c e z m (S.finish f) = balanceValue (S.nextOp u (mix u L n) c e z) m v := by
  have he := h.power (P := S.nextOp u (mix u L n) c e z)
    (G := S.advanceOp u c e z) (fun {_ _} g => track_advance u g c e z) m
  rw [quality,waveCost,S.finish_iterate u h,S.finish_size hL,S.finish_size hL,he.size,h.size,
    balanceValue,even_energy (S.next_adj _ _ _ _ _)]

end Slot

end QuantumSwitch.Accuracy.Optimal.Moments
