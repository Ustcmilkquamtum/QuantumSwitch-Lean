import Accuracy.Allocation.Test.HaarPhaseArms
import Accuracy.Allocation.Test.Opened

/-!
# Agreement on the normalized input and the exact opened-register identity

The matrix indices are (reference, flag) and private records. Retaining
the output half of the new Bell pair supplies the second normalization.
-/

open Matrix QIT MeasureTheory Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
open Score Physical Blocks

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
    (C : Layout I T) (Q : SlotsMap I T H) (d : Color)
    (U : CMatrix I) (j : H.J)

def projected : Matrix (Pair I) (H.P I j) ℂ :=
  Matrix.of fun y w => bellScale I * leftArm C Q d y.1 j w (rotate C d U) y.2 ()

def rotated : Matrix (Pair I) (H.P I j) ℂ :=
  Matrix.of fun y w => ∑ u, U y.2 u * g C Q d j ((y.1,u),w) ()

def discrepancy := mass (projected C Q d U j - rotated C Q d U j)

omit [DecidableEq I] in
theorem entry_diff (w : H.P I j) (i l : I) :
    (projected C Q d U j - rotated C Q d U j) (i,l) w =
      bellScale I * diffVec C Q d i U j w l () := by
  rw [Matrix.sub_apply,projected,rotated,Matrix.of_apply,Matrix.of_apply,diffVec,
    Matrix.sub_apply,mul_sub]
  congr 1
  rw [Matrix.mul_apply,mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [g,flag,inserted,raw,Matrix.of_apply,rightArm,outE,read_eval,ket_eval,put]
  ring

omit [DecidableEq I] in
theorem discrepancy_sum : discrepancy C Q d U j =
    ∑ i, ‖bellScale I‖^2 * ∑ w, mass (diffVec C Q d i U j w) := by
  rw [discrepancy,mass_abs,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [swap_sum]
  simp only [ket_sum,mul_sum,entry_diff,norm_mul,mul_pow]

variable [Nonempty I]

theorem discrepancy_integrable :
    Integrable (fun V : Matrix.unitaryGroup I ℂ => discrepancy C Q d V.val j) unitaryHaarMeasure := by
  simp_rw [discrepancy_sum,ket_sum,diff_combine]
  refine integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ _
  exact integrable_finsetSum _ fun w _ => integrable_finsetSum _ fun _ _ => combine_integrable _

theorem discrepancy_mean :
    (∫ V : Matrix.unitaryGroup I ℂ, discrepancy C Q d V.val j ∂unitaryHaarMeasure) =
      mass (h C Q d j - shared (g C Q d j)) := by
  let F (i : I) (w : H.P I j) (l : I) (V : Matrix.unitaryGroup I ℂ) :=
    ‖combine (coeff C Q d i j w l) V‖^2
  have hi (i w l) : Integrable (F i w l) unitaryHaarMeasure := combine_integrable _
  have hw (i w) : Integrable (fun V => ∑ l, F i w l V) unitaryHaarMeasure :=
    integrable_finsetSum _ fun l _ => hi i w l
  have hi' (i) : Integrable (fun V => ‖bellScale I‖^2 * ∑ w, ∑ l, F i w l V)
      unitaryHaarMeasure := (integrable_finsetSum _ fun w _ => hw i w).const_mul _
  simp_rw [discrepancy_sum,ket_sum,diff_combine,open_mass]
  rw [integral_finsetSum _ (fun i _ => hi' i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_finsetSum _ (fun w _ => hw i w)]
  exact congrArg (_*·) (Finset.sum_congr rfl fun w _ => by
    rw [integral_finsetSum _ (fun l _ => hi i w l)]
    exact Finset.sum_congr rfl fun l _ => combine_mean _)

/-- The equality in (alloc-open), summed over all selected histories. -/
theorem opened_identity :
    (∫ V : Matrix.unitaryGroup I ℂ, ∑ j, discrepancy C Q d V.val j ∂unitaryHaarMeasure) =
      ∑ j, mass (h C Q d j - shared (g C Q d j)) := by
  rw [integral_finsetSum _ (fun j _ => discrepancy_integrable C Q d j)]
  exact Finset.sum_congr rfl fun j _ => discrepancy_mean C Q d j

variable {M N : ℕ} {c : SwitchCircuit T M N} {A : Channel T T} {Q}
    {ε p : ℝ} {hN : 0 < N} {Z : CMatrix (Pair I)}

theorem compare_estimate (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) (V : Matrix.unitaryGroup I ℂ) :
    ∑ j, discrepancy C Q d V.val j ≤ 16 * N * ε := by
  simp only [discrepancy_sum]
  exact avg_bound (H := H) (fun i => trial_bound_circle C d i hs hQ hpos hA V)

theorem opened_estimate (hs : c.Simulates ε) (hQ : Subrealizes c A Q)
    (hpos : PositiveSelection c A hN)
    (hA : A.map = MatrixMap.ofKraus (Physical.kraus C p Z)) :
    ∑ j, mass (h C Q d j - shared (g C Q d j)) ≤ 16 * N * ε := by
  rw [← opened_identity]
  have he := integral_mono (integrable_finsetSum _ fun j _ => discrepancy_integrable C Q d j)
    (integrable_const _) (compare_estimate C d hs hQ hpos hA)
  simpa only [integral_const,probReal_univ,one_smul] using he

end QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
