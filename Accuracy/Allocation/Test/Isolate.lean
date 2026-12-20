import Accuracy.Allocation.Test.Cancel

/-! # The marked cross response for any single contraction -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

theorem split_complete (hQ : Realizes c A Q) (C : Layout I T)
    {K : CMatrix T} (hk : ‖K‖ ≤ 1) :
    responseMap C (selected c A.map (complete C.s K hk).map) =
      physicalTerm C Q K + sumCross C Q (complement (T := T) C.s K) := by
  rw [complete_map (T := T) C.s hk,selected_eval hQ]
  simp only [sumCross,completedOps,Fintype.sum_sum_type,Fintype.sum_unique,Sum.elim_inl,
    Sum.elim_inr,sum_add_distrib,physicalTerm,complement]

theorem split_reset (hQ : Realizes c A Q) (C : Layout I T)
    {K : CMatrix T} (hk : ‖K‖ ≤ 1) :
    responseMap C (selected c A.map (Cut.certain C.s).map) =
      sumCross C Q (resetOp C.s K) + sumCross C Q (complement (T := T) C.s K) := by
  rw [certain_split (T := T) C.s hk,selected_eval hQ]
  simp only [sumCross,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]

theorem cancel_norm {X : Type} [Fintype X] [DecidableEq X]
    {D R P U V : CMatrix X} {a b : ℝ}
    (hd : traceNorm (D + P - U - V) ≤ a) (hr : traceNorm (R + P - V) ≤ a)
    (hb : traceNorm R ≤ b) : traceNorm (D - U) ≤ 2*a + b := by
  have he : D - U = (D + P - U - V - (R + P - V)) + R := by abel
  rw [he,two_mul]
  exact (traceNorm_add_le ..).trans (add_le_add
    ((distance_triangle _ _).trans (add_le_add hd hr)) hb)

theorem isolate [Nonempty I] (hs : c.Simulates ε) (hQ : Realizes c A Q)
    (hpos : PositiveSelection c A hN) (hε : 0 < ε) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) {K : CMatrix T} (hk : ‖K‖ ≤ 1) :
    traceNorm (physicalTerm C Q K - idealTerm C p Z K) ≤ 28 * (N:ℝ)^2 * ε := by
  have hd := marked_close hs hN hε A (complete C.s K hk) (responseMap C) (responseMap_close C)
  have hr := marked_close hs hN hε A (Cut.certain C.s) (responseMap C) (responseMap_close C)
  rw [split_complete hQ C hk,ideal_complete C hA hk] at hd
  rw [split_reset hQ C hk,ideal_reset C hA,sub_zero] at hr
  have hr' := reset_bound hs (subrealizes hQ) hpos C hA hk
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  refine (cancel_norm hd hr hr').trans ?_
  linarith [mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith) hε.le]

end QuantumSwitch.Accuracy.Allocation.Test
