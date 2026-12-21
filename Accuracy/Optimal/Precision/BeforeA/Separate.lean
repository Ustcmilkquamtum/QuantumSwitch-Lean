import Accuracy.Optimal.Precision.FrontA

/-! # The strict prefix and the block containing its last A mark -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision
open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

open Shared World
namespace FirstMark
open Setting

variable {k K q R : ℕ} [NeZero k] [NeZero K] (S : Setting k K q R)
  (C : Circuit k K (2*q)) (a : Tag K) (F : Frames k K) (c e : Bit)
  (p : Trial K) (hc : c ≠ e)

variable (s : Fin q) (l m : Pair k)
include hc

theorem past :
    (S.law C a F).filtration.Past (atA s)
      (S.freeD C a F c e m (Finset.Iio s) (S.state C a F p)) := by
  have hv := S.state_initial C a F p
  refine Filtration.Past.sum _ fun r hr => ?_
  have ht := timeB_earlier r s (Finset.mem_Iio.mp hr)
  rw [differences,Matrix.add_mulVec]
  exact (((S.deltaFirst_mark C a F c e r m).new (hv.mono (Nat.zero_le _))).next.mono
    ((timeA_earlier r r le_rfl).trans ht)).add
      (((S.deltaLast_mark C a F c e r m hc).new (hv.mono (Nat.zero_le _))).next.mono ht)

theorem last :
    (S.law C a F).filtration.Last (atA s)
      (S.frontA C a F c e (S.state C a F p) s l) := by
  apply Filtration.Last.scale
  exact Filtration.Last.sum _ fun m _ =>
    (S.mark_left C a F c e s l m 1 hc).new (past S C a F c e p hc s m)

theorem rare {H : ℝ} {V W : CMatrix (Tape k q)}
    (h : S.Large) (g : S.Sector C a false 1 H V W) :
    Rare q 44 (S.takeTape C a false V)
      (S.frontA C a F c e (S.state C a F p) s l) := by
  apply Rare.scale
  · apply Rare.sum_all h.size.slots h.size.indices
    intro i
    exact S.rare_mark_right C a c e s l i 1 h.size h.fee g.good.before ideal_unit
      ((S.rare_freeD C a F c e i p (Finset.Iio s) g h hc).lower h.size.slots (by decide))
  · rw [norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ h.size.base

theorem future :
    (S.law C a F).filtration.Future (atA s+1)
      (S.freeD C a F c e m Finset.univ (S.state C a F p) -
        S.deltaFirst C a F c e s m *ᵥ S.state C a F p -
        S.freeD C a F c e m (Finset.Iio s) (S.state C a F p)) := by
  let v := S.state C a F p
  have hv := S.state_initial C a F p
  let f := fun r => S.differences C a F c e m r *ᵥ v
  have he : (∑ i, f i) - S.deltaFirst C a F c e s m *ᵥ v - (∑ i ∈ Finset.Iio s, f i) =
      S.deltaLast C a F c e s m *ᵥ v + ∑ i ∈ Finset.Ioi s, f i := by
    rw [OrderSplit.all s,show f s =
      S.deltaFirst C a F c e s m *ᵥ v + S.deltaLast C a F c e s m *ᵥ v
      from Matrix.add_mulVec _ _ _]
    abel
  change (S.law C a F).filtration.Future _ ((∑ i, f i) - _ - (∑ i ∈ Finset.Iio s, f i))
  rw [he]
  refine (((S.deltaLast_mark C a F c e s m hc).new (hv.mono (Nat.zero_le _))).zero.mono
    (timeA_earlier s s le_rfl)).add (Filtration.Future.sum _ fun r hr => ?_)
  have ht := (timeA_earlier s s le_rfl).trans (timeB_earlier s r (Finset.mem_Ioi.mp hr))
  unfold f
  rw [differences,Matrix.add_mulVec]
  exact (((S.deltaFirst_mark C a F c e r m).new (hv.mono (Nat.zero_le _))).zero.mono ht).add
    (((S.deltaLast_mark C a F c e r m hc).new (hv.mono (Nat.zero_le _))).zero.mono
      (ht.trans (timeA_earlier r r le_rfl)))


end FirstMark

end QuantumSwitch.Accuracy.Optimal.Precision
