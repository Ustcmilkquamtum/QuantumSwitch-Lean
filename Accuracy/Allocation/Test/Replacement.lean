import Accuracy.Allocation.Test.Read
import Accuracy.Allocation.Test.Compare

/-! # Identifying the two control amplitudes for the replacement call -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def noLoss (x : Option (Letter I)) : ℂ := if x.isSome then 0 else 1

theorem at_s (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Option (Letter I)) (y : T) :
    Physical.kraus C p Z x y C.s = if y = C.s then noLoss x else 0 := by
  cases x with
  | none => simp [Physical.kraus,idle_off C p (not_onData_s C),noLoss]
  | some x => simp [Physical.kraus,erased,emit_off C p (L Z) x (not_onData_s C),noLoss]

theorem right_s (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Option (Letter I)) (V : CMatrix T) (y : T) :
    (V * Physical.kraus C p Z x) y C.s = V y C.s * noLoss x := by
  simp [Matrix.mul_apply,at_s,mul_ite]

theorem left_s (C : Layout I T) (p : ℝ) (Z : CMatrix (Pair I))
    (x : Option (Letter I)) {V : CMatrix T} (hv : ∀ y, y ≠ C.s → V y C.s = 0) (y : T) :
    (Physical.kraus C p Z x * V) y C.s = V y C.s * noLoss x := by
  rw [Matrix.mul_apply,sum_eq_single C.s]
  · rw [at_s]
    by_cases h : y = C.s
    · simp [h,mul_comm]
    · simp [h,hv y h]
  · exact fun i _ hi => by rw [hv i hi,mul_zero]
  · simp

theorem replace_estimate (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) :
    ∑ j, mass (replacement C Q 0 j - flipped (replacement C Q 1 j)) ≤ 16 * N * ε := by
  have hz (x : Option (Letter I)) (V : CMatrix T)
      (hv : Admissible C.s (Matrix.single C.s C.s 1) V) :
      (1 : CMatrix T.controlled) * (switchOp (Physical.kraus C p Z x) V * ket ((0:Fin 2),C.s)) =
      flip T * (switchOp (Physical.kraus C p Z x) V * ket ((1:Fin 2),C.s)) := by
    have hx : ∀ y, y ≠ C.s → V y C.s = 0 := by
      intro y hy
      rcases hv with rfl|rfl|h
      · simp [Ne.symm hy]
      · simp [hy]
      · exact h y C.s hy
    rw [Matrix.one_mul]
    ext ⟨b,y⟩ ⟨⟩
    rw [flip_apply,ket_eval,ket_eval]
    fin_cases b <;> simp [right_s,left_s C p Z x hx]
  have he := compare hs hQ hpos hA (s := C.s) (ket_mass ((0:Fin 2),C.s)) (ket_mass ((1:Fin 2),C.s))
    (TwoSided.opNorm_one_le T.controlled) (flip_norm T) (single_norm _ _) hz
  refine le_trans (le_of_eq ?_) he
  refine sum_congr rfl fun j _ => ?_
  rw [mass_abs,Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [mass_abs,Matrix.one_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ⟨b,y⟩ _ => ?_
  simp only [Fintype.sum_unique,Matrix.sub_apply]
  rw [flip_apply]
  rw [← show ket ((0 : Fin 2),C.s) = Matrix.single (0,C.s) () 1 from rfl,
    ← show ket ((1 : Fin 2),C.s) = Matrix.single (1,C.s) () 1 from rfl,ket_eval,ket_eval]
  rfl

end QuantumSwitch.Accuracy.Allocation.Test
