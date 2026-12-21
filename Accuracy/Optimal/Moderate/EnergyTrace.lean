import Accuracy.Optimal.Moderate.EnergyStep

/-! # Prefix bounds for the private instrument in every fixed direction -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

open Shared
open scoped MatrixOrder ComplexOrder Kronecker

open Gaussian

variable {k n : ℕ} [NeZero k] {w : Fin k → ℂ}

namespace Thresholds

variable (R : Thresholds k)

variable {C : Protocol k n} {m : ℕ}

def reserve (E : Ensemble (R.instrument n) C) (d : Bit)
    (t : Fin n) (w : Fin k → ℂ) (v : State C) :=
  ∑ i, energy t (R.value d (E.state i) w)
    (paint (E.selected (R.pick n .pass d) i) (tint w) (E.vector i v))

omit [NeZero k] in
theorem reserve_start (d : Bit) (t : Fin n) (hw : lengthSq w ≤ 1)
    (u : Batch C (Memory (Bank.initial k,Bank.initial k))) :
    energy t (R.value d (Bank.initial k,Bank.initial k) w) (paint ∅ (tint w) u) ≤
      Real.exp (6 * (1/4) * R.height d) * weight u := by
  rw [paint_empty,← energy_scalar t]
  exact energy_mono _ (R.value_initial d hw) _

set_option maxHeartbeats 1000000 in
theorem reserve_step (E : Ensemble (R.instrument n) C) (d : Bit) (t s : Fin n)
    (hw : lengthSq w ≤ 1) (D : Geometry k) (v : State C)
    (hn : ∀ i, s ∉ E.selected (R.pick n .pass d) i) (hv : ∀ i, Vacant s (E.vector i v)) :
    R.reserve (E.advance s D) d t w v ≤ R.reserve E d t w v := by
  rw [reserve,Ensemble.advance_sum,reserve]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only [Ensemble.advance]
  exact R.read_step (C := C) (u := E.vector i v) (I := E.selected (R.pick n .pass d) i)
    d (E.state i) t hw (hn i) D (hv i)

theorem reserve_le (D : Fin n → Geometry k) (hm : m ≤ n) (d : Bit) (t : Fin n)
    (hw : lengthSq w ≤ 1) (v : State C) :
    R.reserve (R.scan C D m) d t w v ≤ Real.exp (6 * (1/4) * R.height d) * weight v := by
  induction m with
  | zero =>
    let E := Ensemble.seed (R.instrument n) C
    change R.reserve E d t w v ≤ _
    rw [← Ensemble.seed_total (R.instrument n) C v,Ensemble.total,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact R.reserve_start d t hw (E.vector i v)
  | succ m ih =>
    let s : Fin n := ⟨m,hm⟩
    refine le_trans ?_ (ih (Nat.le_of_succ_le hm))
    unfold scan
    rw [Ensemble.run_succ _ _ _ hm]
    refine R.reserve_step _ d t s hw (D s) v (fun i => ?_) (fun i => ?_)
    · exact fun h => Nat.lt_irrefl m
        (Ensemble.selected_lt (R.instrument n) C D m i (R.pick n .pass d) h)
    · exact Ensemble.scan_vacant (R.instrument n) C D (Ensemble.chronology n m)
        (by rw [Ensemble.mem_chronology]; simp [s]) i v

theorem energy_bound (z : Config k) (I : Finset (Fin n)) (d : Bit) (t : Fin n)
    (hw : lengthSq w ≤ 1) {u : Batch C (Memory z)}
    (he : stageX t ((1 : CMatrix (Fin k)) ⊗ₖ R.support z) u = u) :
    weight (paint I (tint w) u) ≤ energy t (R.value d z w) (paint I (tint w) u) := by
  refine le_trans ?_ (energy_mono t (R.value_le d z hw) _)
  rw [energy,← paint_memory,he,overlap_self,Complex.ofReal_re]

theorem directional (D : Fin n → Geometry k) (hm : m ≤ n) (d : Bit) (t : Fin n)
    (hw : lengthSq w ≤ 1) (v : State C) :
    ∑ i : (R.scan C D m).Index,
      weight (paint (R.sites .pass d i) (tint w) ((R.scan C D m).vector i v)) ≤
      Real.exp (6 * (1/4) * R.height d) * weight v := by
  refine le_trans ?_ (R.reserve_le D hm d t hw v)
  refine Finset.sum_le_sum fun i _ => ?_
  let E := R.scan C D m
  exact R.energy_bound (E.state i) (R.sites .pass d i) d t hw
    (Ensemble.scan_ready (R.instrument n) C D (Ensemble.chronology n m) i t v)

end Thresholds


end QuantumSwitch.Accuracy.Optimal.Moderate
