import Accuracy.Allocation.Test.ResetTest

/-! # Cancelling the common completion before extracting a Fourier coefficient -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

variable {B : Type} [Fintype B]

def sumCross (C : Layout I T) (Q : SlotsMap I T H) (K : B → CMatrix T) :=
  ∑ j, ∑ w, ∑ l, cross C (Q j w (K l))

def physicalTerm (C : Layout I T) (Q : SlotsMap I T H) (K : CMatrix T) :=
  ∑ j, ∑ w, cross C (Q j w K)

def idealTerm (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I)) (K : CMatrix T) :=
  ∑ x, cross C (switchOp (Physical.kraus C p Z x) K)

theorem selected_eval (hQ : Realizes c A Q) (C : Layout I T) (K : B → CMatrix T) :
    responseMap C (selected c A.map (MatrixMap.ofKraus K)) = sumCross C Q K := by
  rw [← expanded hQ,responseMap_kraus]
  simp only [sumCross,Fintype.sum_sigma,Fintype.sum_prod_type,slotKraus]

theorem cross_energy (C : Layout I T) (V : CMatrix T.controlled) :
    traceNorm (cross C V) ≤ (mass (wave C 1 V) + mass (wave C 0 V))/2 := by
  refine (purified_cross _ _).trans ?_
  have h := sq_nonneg (Real.sqrt (mass (wave C 1 V)) - Real.sqrt (mass (wave C 0 V)))
  nlinarith [Real.sq_sqrt (mass_nonneg (wave C 1 V)),Real.sq_sqrt (mass_nonneg (wave C 0 V))]

theorem reset_bound [Nonempty I] (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) {K : CMatrix T} (hk : ‖K‖ ≤ 1) :
    traceNorm (sumCross C Q (resetOp C.s K)) ≤ 4*N*ε := by
  refine le_trans (traceNorm_sum_le_sum_traceNorm _ _) ?_
  have hu := sum_le_sum (s := univ) fun j _ =>
    (traceNorm_sum_le_sum_traceNorm _ _).trans (sum_le_sum (s := univ) fun w _ =>
      (traceNorm_sum_le_sum_traceNorm _ _).trans (sum_le_sum (s := univ) fun l _ =>
        cross_energy C (Q j w (resetOp C.s K l))))
  refine hu.trans ?_
  simp only [← sum_div,sum_add_distrib]
  linarith [reset_test hs hQ hpos C hA 0 hk,reset_test hs hQ hpos C hA 1 hk]

theorem ideal_spare (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Option (Letter I)) (K : CMatrix T) (l : T) :
    cross C (switchOp (Physical.kraus C p Z x) (resetOp C.s K l)) = 0 := by
  rw [cross,spare_zero C 1 _ _ (spare_ops (T := T) C.s K l),Matrix.zero_mul]

theorem ideal_reset (C : Layout I T) (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) :
    responseMap C (qSwitch A (Cut.certain C.s)).map = 0 := by
  rw [qSwitch_map_eq_ofKraus _ _ hA (certain_map C.s),responseMap_kraus]
  refine sum_eq_zero fun ⟨x,l⟩ _ => ?_
  rw [cross,spare_zero C 1 _ _ (fun y _ hy => by simp [Ne.symm hy]),Matrix.zero_mul]

theorem ideal_complete (C : Layout I T) (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z))
    {K : CMatrix T} (hk : ‖K‖ ≤ 1) :
    responseMap C (qSwitch A (complete C.s K hk)).map = idealTerm C p Z K := by
  rw [qSwitch_map_eq_ofKraus _ _ hA (complete_map (T := T) C.s hk),responseMap_kraus]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_unique,completedOps,
    Sum.elim_inl,Sum.elim_inr,ideal_spare,sum_const_zero,add_zero,idealTerm]

end QuantumSwitch.Accuracy.Allocation.Test
