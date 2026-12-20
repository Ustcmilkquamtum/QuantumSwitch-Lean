import Accuracy.Allocation.Test.TraceChange
import Accuracy.Allocation.Test.Distances

/-! # Passing through the same flag, before and after opening the input -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

variable [Nonempty I]

theorem near_direct (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (hε : 0 ≤ ε) :
    traceNorm (withDirect C Q - withFlag C Q) ≤ 16*N*ε + 8*N*Real.sqrt ε := by
  have he (d : Color) : ∑ j, mass (flagVec C Q d j) ≤ N := by
    simp only [flag_mass]
    exact flag_bound_total hQ C d
  rw [withDirect,withFlag,← sum_sub_distrib]
  refine (traceNorm_sum_le_sum_traceNorm _ _).trans ?_
  exact cross_near (directVec C Q 1) (directVec C Q 0) (flagVec C Q 1) (flagVec C Q 0)
    (Nat.cast_nonneg N) hε (direct_distance hs hQ hpos C hA 1)
    (direct_distance hs hQ hpos C hA 0) (he 1) (he 0)

theorem near_open (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (hε : 0 ≤ ε) :
    traceNorm (Allocation.response C Q - withFlag C Q) ≤ 16*N*ε + 8*N*Real.sqrt ε := by
  let V := fun d j => shared (g C Q d j)
  have he (d : Color) : ∑ j, mass (V d j) ≤ N := by
    simp only [V,mass_shared]
    exact flag_bound_total hQ C d
  have hn := cross_near (h C Q 1) (h C Q 0) (V 1) (V 0)
    (Nat.cast_nonneg N) hε (open_estimate hs hQ hpos C hA 1)
    (open_estimate hs hQ hpos C hA 0) (he 1) (he 0)
  rw [Allocation.response,withFlag,← sum_sub_distrib]
  refine (traceNorm_sum_le_sum_traceNorm _ _).trans (le_trans ?_ hn)
  refine sum_le_sum fun j _ => ?_
  rw [← flag_partial,← partialTraceB_sub]
  exact traceNorm_partialTraceB_le_matrix _

theorem transfer_response (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (hε : 0 ≤ ε) :
    traceNorm (Allocation.response C Q - withDirect C Q) ≤ 32*N*ε + 16*N*Real.sqrt ε := by
  have h₁ := near_direct hs hQ hpos C hA hε
  have h₂ := near_open hs hQ hpos C hA hε
  rw [← sub_sub_sub_cancel_right (Allocation.response C Q) (withDirect C Q) (withFlag C Q)]
  exact (distance_triangle _ _).trans (by linarith)

end QuantumSwitch.Accuracy.Allocation.Test
