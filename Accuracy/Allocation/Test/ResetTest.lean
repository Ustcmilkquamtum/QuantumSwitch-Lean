import Accuracy.Allocation.Test.CrossProbe

/-! # The complete reset has zero ideal flag probability -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

omit [DecidableEq I] in
theorem spare_zero (C : Layout I T) (d : Color) (U V : CMatrix T)
    (hv : ∀ x y, x ≠ C.s → V x y = 0) : wave C d (switchOp U V) = 0 := by
  ext i _
  have hn : C.F i.2 ≠ C.s := by simp [Layout.F,Layout.s]
  simp [wave,Matrix.mul_apply,hv _ _ hn]

theorem id_zero (C : Layout I T) (d : Color) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Option (Letter I)) :
    wave C d (switchOp (Physical.kraus C p Z x) 1) = 0 := by
  ext i _
  have he := data_support C p Z x d i.1 (C.F i.2) (by simp [Layout.F,Layout.D])
    (fun _ => by simp [Layout.F,Layout.E])
  simp [wave,he]

set_option maxHeartbeats 550000 in
theorem reset_test [Nonempty I] (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color)
    {K : CMatrix T} (hk : ‖K‖ ≤ 1) :
    ∑ j, ∑ w, ∑ l, mass (wave C d (Q j w (resetOp C.s K l))) ≤ 4*N*ε := by
  have hr : MatrixMap.IsCompletelyPositive
      ((Cut.certain C.s).map - MatrixMap.ofKraus (resetOp C.s K)) := by
    rw [reset_pair C.s hk]
    exact remainder C.s hk
  have hu := selection hs hQ hpos (Cut.certain C.s) (resetOp C.s K) hr (phi C d) (phi_mass C d)
    (read (indexF C)) (read_norm (index_inj C))
  have hi : value (phi C d) (read (indexF C)) (qSwitch A (Channel.idChannel T)).map = 0 := by
    apply zero_value hA (identity_family T)
    intro x _
    rw [wave_read,id_zero]
  have hz : value (phi C d) (read (indexF C)) (qSwitch A (Cut.certain C.s)).map = 0 := by
    apply zero_value hA (certain_map C.s)
    intro x z
    rw [wave_read]
    exact spare_zero _ _ _ _ fun i _ h => by simp [Ne.symm h]
  rw [mix_value,hi,hz] at hu
  simp only [sub_zero,mul_zero,zero_add] at hu
  refine le_trans (le_of_eq ?_) hu
  refine sum_congr rfl fun j _ => sum_congr rfl fun w _ => sum_congr rfl fun l _ => ?_
  rw [wave_read]

theorem spare_ops (s : T) (K : CMatrix T) (l : T) :
    ∀ x y, x ≠ s → resetOp s K l x y = 0 := by
  intro x y hx
  simp [resetOp,Matrix.mul_apply,Ne.symm hx]

def complement (s : T) (K : CMatrix T) :=
  resetOp s (CFC.sqrt (1 - Kᴴ * K))

theorem sumKraus {X B D : Type} [Fintype X] [DecidableEq X] [Fintype B] [Fintype D]
    (F : B → CMatrix X) (G : D → CMatrix X) :
    MatrixMap.ofKraus (Sum.elim F G) = MatrixMap.ofKraus F + MatrixMap.ofKraus G := by
  apply LinearMap.ext
  intro ρ
  simp [MatrixMap.ofKraus,Fintype.sum_sum_type]

theorem certain_split (s : T) {K : CMatrix T} (hk : ‖K‖ ≤ 1) :
    (Cut.certain s).map =
      MatrixMap.ofKraus (Sum.elim (resetOp s K) (complement (T := T) s K)) := by
  have he := reset_pair s hk
  rw [complete_map (T := T) s hk,completedOps,sumKraus,← show Circuit.ad K = MatrixMap.ofKraus (fun _ : Unit => K) from rfl,add_sub_cancel_left] at he
  rw [sumKraus,add_comm]
  exact (sub_eq_iff_eq_add.mp he)

end QuantumSwitch.Accuracy.Allocation.Test
