import Accuracy.Allocation.Test.Variance
import Accuracy.Allocation.Test.Input

/-! # Projection orthogonal to the input and the Bell data residual -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

theorem rejected_bound (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) (o : I)
    (U : Matrix.unitaryGroup I ℂ) :
    HaarX.rejected (measured C Q d) (HaarX.x o U) ≤ 16 * N * ε := by
  let x := HaarX.x o U
  let P : CMatrix I := 1 - x * xᴴ
  let B : Matrix I T.controlled ℂ := read (fun i => ((0:Fin 2),C.D d i))
  have hb : ‖P * B‖ ≤ 1 := (TwoSided.left_contraction (HaarX.reject_norm o U) B).trans
    (D_read C d)
  have hu := forbidden hs hQ hpos hA (s := C.s) (mass_ket ((0:Fin 2),C.s)) hb
    (insert_norm C d (HaarX.x_norm o U))
    (insert_ideal C p Z d x (HaarX.reject_zero o U))
  refine le_trans (le_of_eq ?_) hu
  rw [HaarX.rejected,Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_assoc,Matrix.mul_assoc P B]
  dsimp only [B]
  rw [measured_eval]

omit [DecidableEq I] in
theorem data_trace (C : Layout I T) (Q : SlotsMap I T H) (d : Color)
    (j : H.J) (w : H.P I j) :
    a C Q d j w () = (measured C Q d ⟨j,w⟩).trace / Fintype.card I := by
  simp only [a,data,Matrix.of_apply,inserted,raw,← mul_sum,← mul_assoc,bell_square,
    measured,amp,put,Matrix.trace,Matrix.diag_apply,div_eq_inv_mul]

theorem variance_le (C : Layout I T) (Q : SlotsMap I T H) (p : ℝ) (d : Color) :
    variance C Q p 0 d ≤ HaarX.residual (measured C Q d) := by
  rw [variance,HaarX.residual,Fintype.sum_sigma]
  refine sum_le_sum fun j _ => ?_
  simp only [mul_sum]
  rw [swap_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mass_abs,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => le_trans ?_
    (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i))
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply_eq,mul_one,
    norm_mul,mul_pow,deltaD,data_trace]
  simp [measured,scale]

end QuantumSwitch.Accuracy.Allocation.Test
