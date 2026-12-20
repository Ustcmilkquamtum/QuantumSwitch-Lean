import Accuracy.Blocks.Suffix

/-!
# The selected two-block outputs

We evaluate the continuation with the identity in both slots. This
makes it a fixed isometry independent of the experiment. On every
selected branch the actual continuation has the same channel because
all queries of the starting label have already occurred.
-/

open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Blocks
open Cut Score

variable {T J : Register} {I : Type} [Fintype I] [DecidableEq I]
  (V : ReferenceIsometry I T) (e : T) (D : Events T J) (s : Fin 2)

abbrev chosen (D : Events T J) (j : Picks D) := D j.val

abbrev memory (D : Events T J) (j : Picks D) : Register :=
  Register.of (Env (T × (chosen D j).stop.R) T)

def readout : Exposure (chosen D) (memory D) :=
  fun j => lift ((chosen D j).stop.suffix (Channel.idChannel T) (Channel.idChannel T))

def emitted := expose V e (chosen D) s (readout D)

theorem emitted_poly :
    Cut.Polynomial (emitted V e D s) (fun j => (chosen D j).path.q) :=
  exposed_polynomial _ _ _ _ _

theorem emitted_hidden (K L : CMatrix I) (j : Picks D) :
    hidden (emitted V e D s K L j) = localState V (trial V e K L) (D j) s :=
  exposed_hidden V e (chosen D) s _ (fun _ => lift_iso _) K L j

def branch (F : Trial T I) (A : Channel T T) (j : J) :=
  forget (reference ((D j).run F A (Channel.idChannel T)) (prepare V s))

theorem branch_nonneg (F : Trial T I) (A : Channel T T) (j : J) :
    0 ≤ branch V D s F A j := by
  rw [branch,Route.run,Path.operation,← lifted_return]
  exact visible_nonneg _

variable {S : Type} [DecidableEq S] {a : S → Bool} {Ω : Finset S} {c : Machine S T Ω}
  {D s} {ε : ℝ}

theorem emitted_visible (d : Routes a c J D) (hc : Consecutive a c) (A : Channel T T)
    (K L : CMatrix I) (j : Picks D) :
    visible (emitted V e D s K L j) = branch V D s (trial V e K L) A j := by
  rw [branch,Route.run,d.full hc j j.property A (Channel.idChannel T),
    Path.operation,← lifted_return]
  rfl

theorem emitted_le (d : Routes a c J D) (hc : Consecutive a c)
    (K L : CMatrix I) (A : Channel T T) (ha : A.map = (trial V e K L).run) :
    view (emitted V e D s K L) ≤
      forget (reference (process a c A (Channel.idChannel T)).map (prepare V s)) := by
  rw [view,process_map,d.total _ _ _ ha,reference_sum,forget_sum]
  simp only [emitted_visible V e d hc A]
  exact sub_le (fun j => (D j).picked) _ (branch_nonneg V D s (trial V e K L) A)

theorem emitted_test [Nonempty I] (d : Routes a c J D) (hc : Consecutive a c)
    (h : Simulates a c s ε) {K L : CMatrix I} (ht : Kᴴ * K + Lᴴ * L = 1)
    {E : CMatrix (I × T)} (he : Good E) :
    (E * view (emitted V e D s K L)).trace.re ≤ (E * ideal V e K L).trace.re + ε := by
  have ha := channel_run V e K L ht
  have hw := forget_test (h _ (Channel.idChannel T)) (prepare V s) (prepare_mass V s) he
    (A := process a c (channel V e K L ht) (Channel.idChannel T))
  rw [prepare,forget_ideal,reference_ideal] at hw
  refine le_trans ?_ hw
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm E]
  exact pair_mono (emitted_le V e d hc K L _ ha) he.1

end QuantumSwitch.Accuracy.Blocks
