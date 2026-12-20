import Accuracy.Cut.Simulation
import Accuracy.Cut.Channel

/-!
# Probabilities of the initial order choice

The branch weight is for the Bell input, averaged over the encoded
target. The instrument is free to use the input target to choose the
order. This file does not assume the selection weights agree on the
two control values.
-/

open Matrix QIT
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Cut
open Score Circuit

variable {S : Type} [DecidableEq S] {T J : Register} {Ω : Finset S}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem sub_sum {α : Type} [Fintype α] {M : Type} [AddCommMonoid M] (p : α → Bool)
    (f : α → M) : (∑ j : {j // p j}, f j) = ∑ j, if p j then f j else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (p := fun j => p j) (by simp) f).symm

theorem sub_le {α : Type} [Fintype α] {M : Type} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (p : α → Bool) (f : α → M) (hf : ∀ j, 0 ≤ f j) :
    (∑ j : {j // p j}, f j) ≤ ∑ j, f j := by
  rw [sub_sum]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact hf i

def startMass (a : S → Bool) (c : Machine S T Ω) (V : ReferenceIsometry I T) (s : Fin 2) :=
  (starts a c (Channel.idChannel T) (Channel.idChannel T)
    (prepare V s * (prepare V s)ᴴ)).trace.re

theorem startMass_add (a : S → Bool) (c : Machine S T Ω) (V : ReferenceIsometry I T)
    (s : Fin 2) (h : Ω.Nonempty) :
    startMass a c V s + startMass (other a) c V s = 1 := by
  rw [startMass,startMass,← Complex.add_re,← Matrix.trace_add,← LinearMap.add_apply,
    starts_sum _ _ h, run_tp _ _ (fill_tp _ _ _)]
  exact prepare_mass _ _

variable {a : S → Bool} {c : Machine S T Ω} {s t : Fin 2} {ε : ℝ} {D : Events T J}

abbrev Picks (D : Events T J) := {j : J // (D j).picked}

theorem Routes.normalized (d : Routes a c J D) (V : ReferenceIsometry I T)
    (F : Trial T I) (A : Channel T T) (ha : A.map = F.run) (s : Fin 2) :
    ∑ j, (localState V F (D j) s).trace.re = 1 := by
  have he := c.run_tp _ (fill_tp a A A) (prepare V s * (prepare V s)ᴴ)
  rw [d.total F A A ha, LinearMap.sum_apply,Matrix.trace_sum] at he
  rw [← Complex.re_sum]
  refine Eq.trans (congrArg Complex.re ?_) (prepare_mass V s)
  exact (Finset.sum_congr rfl fun j _ =>
    ((D j).run_trace F A A (prepare V s)).symm).trans he

omit [Nonempty I] in
theorem Routes.weight (d : Routes a c J D) (V : ReferenceIsometry I T)
    (F : Trial T I) (A : Channel T T) (ha : A.map = F.run) (s : Fin 2) :
    ∑ j : Picks D, (localState V F (D j) s).trace.re = startMass a c V s := by
  rw [startMass, starts_trace a c _ _ A A, d.selected F A A ha,
    ← sub_sum (fun j => (D j).picked) (fun j => (D j).run F A A),
    LinearMap.sum_apply,Matrix.trace_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg Complex.re
    ((D j.val).run_trace F A A (prepare V s)).symm

theorem Routes.weight_le (d : Routes a c J D) (V : ReferenceIsometry I T)
    (F : Trial T I) (A : Channel T T) (ha : A.map = F.run) (s : Fin 2) :
    startMass a c V s ≤ 1 := by
  rw [← d.weight V F A ha s, ← d.normalized V F A ha s]
  exact sub_le (fun j => (D j).picked) (fun j => (localState V F (D j) s).trace.re)
    (fun j => mass_nonneg ((D j).before F (prepare V s)))

theorem Routes.weight_close (d : Routes a c J D) (h : Simulates a c s ε) (ht : s ≠ t)
    (he : 0 ≤ ε) (V : ReferenceIsometry I T) (e : T) :
    |startMass a c V s - startMass a c V t| ≤ 8 * Real.sqrt ε + 2 * ε := by
  let F := trial V e 1 0
  have hK : (1 : CMatrix I)ᴴ * 1 + (0 : CMatrix I)ᴴ * 0 = 1 := by simp
  let A := channel V e 1 0 hK
  have ha : A.map = F.run := channel_run V e 1 0 hK
  rw [← d.weight V F A ha s, ← d.weight V F A ha t, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let R (j : J) := localState V F (D j) s - localState V F (D j) t
  refine le_trans ?_ ((sub_le (fun j => (D j).picked) (fun j => traceNorm (R j))
    (fun j => traceNorm_nonneg _)).trans (d.identity_control h ht he V F A ha))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Complex.sub_re,← Matrix.trace_sub]
  exact abs_real_trace_le _

end QuantumSwitch.Accuracy.Cut
