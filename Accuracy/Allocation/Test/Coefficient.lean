import Accuracy.Allocation.Test.Arms
import Accuracy.Allocation.Test.Orthogonality

/-! # Recovering all entries of the opened register by orthogonality -/

open Matrix QIT Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test
open Score Physical

open MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
  {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q : SlotsMap I T H}
  {ε : ℝ} {hN : 0 < N}

variable {p : ℝ} {Z : CMatrix (Pair I)}

def coeff (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (i : I)
    (j : H.J) (w : H.P I j) (l : I) (a : Pair I) :=
  Q j w (Matrix.single (C.F a.1) (C.E d a.2) 1) (0,C.F l) (0,C.D d i) -
    if a.1 = l then amp C Q 1 d i j w (1,C.E d a.2) else 0

theorem diff_combine (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (i : I)
    (j : H.J) (w : H.P I j) (l : I) (U : Matrix.unitaryGroup I ℂ) :
    diffVec C Q d i U.val j w l () = combine (coeff C Q d i j w l) U := by
  rw [diffVec,Matrix.sub_apply,leftArm,outF,read_eval,ket_eval,rotate_unit,map_sum,
    Matrix.sum_apply,Matrix.mul_apply,combine]
  simp only [coeff,mul_sub,sum_sub_distrib,map_smul,Matrix.smul_apply,smul_eq_mul]
  congr 1
  rw [Fintype.sum_prod_type]
  simp [rightArm,outE,read_eval,ket_eval,amp,mul_ite,Finset.sum_ite_irrel]

variable [Nonempty I]

theorem coeff_bound (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN) (C : Layout I T)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (d : Color) (i : I) :
    ∑ j, ∑ w, ∑ l, ‖bellScale I‖^2 * ∑ a, ‖coeff C Q d i j w l a‖^2 ≤ 16 * N * ε := by
  let V (j : H.J) (w : H.P I j) (l : I) (U : Matrix.unitaryGroup I ℂ) :=
    ‖combine (coeff C Q d i j w l) U‖^2
  have hi (j : H.J) (w : H.P I j) (l : I) : Integrable (V j w l) unitaryHaarMeasure :=
    combine_integrable _
  have hw (j : H.J) (w : H.P I j) :
      Integrable (fun U => ∑ l, V j w l U) unitaryHaarMeasure :=
    integrable_finsetSum _ fun l _ => hi _ _ l
  have hj (j : H.J) :
      Integrable (fun U => ∑ w, ∑ l, V j w l U) unitaryHaarMeasure :=
    integrable_finsetSum _ fun w _ => hw _ w
  have hh (U : Matrix.unitaryGroup I ℂ) :
      ∑ j, ∑ w, ∑ l, V j w l U ≤ 16 * N * ε := by
    simpa only [ket_sum,diff_combine] using diff_bound hs hQ hpos C hA d i U
  have he := integral_mono (integrable_finsetSum _ (fun j _ => hj j))
    (integrable_const _) hh
  simp only [integral_finsetSum _ (fun j _ => hj j),integral_finsetSum _ (fun w _ => hw _ w),
    integral_finsetSum _ (fun l _ => hi _ _ l),integral_const,probReal_univ,one_smul] at he
  simpa only [V,combine_mean] using he

end QuantumSwitch.Accuracy.Allocation.Test
