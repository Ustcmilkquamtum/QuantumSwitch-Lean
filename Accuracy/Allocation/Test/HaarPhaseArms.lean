import Accuracy.Allocation.Test.HaarPhaseBasic

/-! # Extracting the desired linear response of a selected slot -/

open Matrix QIT MeasureTheory Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
open Score Physical Blocks

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
    (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (i : I) (U : CMatrix I)
    (j : H.J) (w : H.P I j)

omit [DecidableEq I] in
theorem tagged_trial (z : ℂ) :
    trialVec C Q d i U z j w =
      tagged (leftArm C Q d i j w (rotate C d U)) (leftArm C Q d i j w (put C d i))
        (U * rightArm C Q d j w (rotate C d U)) (U * rightArm C Q d j w (put C d i)) z := by
  simp only [trialVec,tagged,leftArm,rightArm,map_add,map_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]

omit [DecidableEq I] in
theorem trial_coefficient :
    (∫ z : Circle, conj (z:ℂ) • trialVec C Q d i U z j w ∂circleLaw) =
      diffVec C Q d i U j w := by
  simp_rw [tagged_trial]
  exact coeff_one _ _ _ _

omit [DecidableEq I] in
theorem trial_energy : mass (diffVec C Q d i U j w) ≤
    ∫ z : Circle, mass (trialVec C Q d i U z j w) ∂circleLaw := by
  simp_rw [tagged_trial]
  exact tagged_lower _ _ _ _

omit [DecidableEq I] in
theorem trial_integrable :
    Integrable (fun z : Circle => mass (trialVec C Q d i U z j w)) circleLaw := by
  simp_rw [tagged_trial]
  exact tagged_integrable _ _ _ _

variable {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q}
    {ε p : ℝ} {hN : 0 < N} {Z : CMatrix (Pair I)}

theorem trial_bound_circle (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (V : Matrix.unitaryGroup I ℂ) :
    ∑ j, ∑ w, mass (diffVec C Q d i V.val j w) ≤ 16 * N * ε := by
  have hi (j : H.J) :
      Integrable (fun z : Circle => ∑ w, mass (trialVec C Q d i V.val z j w)) circleLaw :=
    integrable_finsetSum _ fun w _ => trial_integrable _ _ _ _ _ _ _
  have he := integral_mono (integrable_finsetSum _ (fun j _ => hi j)) (integrable_const _)
    (fun z => trial_bound hs hQ hpos C hA d i V (Circle.norm_coe z))
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun j _ => hi j)] at he
  refine le_trans (sum_le_sum (fun j _ => ?_)) he
  rw [integral_finsetSum _ (fun w _ => trial_integrable C Q d i V.val j w)]
  exact sum_le_sum fun w _ => trial_energy _ _ _ _ _ _ _

end QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
