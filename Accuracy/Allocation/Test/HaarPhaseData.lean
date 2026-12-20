import Accuracy.Allocation.Test.HaarPhaseOpen
import Accuracy.Allocation.Test.Input
import Accuracy.Allocation.Test.HaarXTrace

/-! # Arbitrary input x, then its first Haar moment -/

open Matrix QIT MeasureTheory Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
open Score Physical Blocks

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register} {H : History}
    (C : Layout I T) (Q : SlotsMap I T H) (d : Color) (U : CMatrix I)
    (j : H.J) (w : H.P I j)

def dataKet (C : Layout I T) (d : Color) (x : Ket I) : Ket T.controlled :=
  ∑ i, x i () • ket ((0:Fin 2),C.D d i)

def dataArm (x : Ket I) (K : CMatrix T) :=
  outF C * (Q j w K * dataKet C d x)

def onInput (x : Ket I) (z : ℂ) :=
  let K := rotate C d U + z • insertKet C d x
  z • dataArm C Q d j w x K - U * rightArm C Q d j w K

def responseMatrix : CMatrix I :=
  Matrix.of fun l i => diffVec C Q d i U j w l ()

omit [DecidableEq I] in
theorem tagged_input (x : Ket I) (z : ℂ) :
    onInput C Q d U j w x z =
      tagged (dataArm C Q d j w x (rotate C d U)) (dataArm C Q d j w x (insertKet C d x))
        (U * rightArm C Q d j w (rotate C d U)) (U * rightArm C Q d j w (insertKet C d x)) z := by
  simp only [onInput,tagged,dataArm,rightArm,map_add,map_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]

omit [DecidableEq I] in
theorem response_on (x : Ket I) :
    responseMatrix C Q d U j w * x =
      dataArm C Q d j w x (rotate C d U) - U * rightArm C Q d j w (insertKet C d x) := by
  simp only [dataArm,dataKet,insertKet,rightArm,map_sum,map_smul,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul,← Finset.sum_sub_distrib]
  ext l ⟨⟩
  rw [Matrix.mul_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [responseMatrix,Matrix.of_apply,diffVec,leftArm,rightArm,Matrix.smul_apply,
    Matrix.sub_apply,smul_eq_mul]
  ring

omit [DecidableEq I] in
/-- The frequency-one coefficient is linear in the arbitrary input x,
although the original arm evaluated at the phase-dependent call is not. -/
theorem input_coefficient (x : Ket I) :
    (∫ z : Circle, conj (z:ℂ) • onInput C Q d U j w x z ∂circleLaw) =
      responseMatrix C Q d U j w * x := by
  simp_rw [tagged_input,response_on]
  exact coeff_one _ _ _ _

omit [DecidableEq I] in
theorem input_energy (x : Ket I) :
    mass (responseMatrix C Q d U j w * x) ≤
      ∫ z : Circle, mass (onInput C Q d U j w x z) ∂circleLaw := by
  simp_rw [tagged_input,response_on]
  exact tagged_lower _ _ _ _

variable [Nonempty I] (o : I)

theorem input_mean :
    (∫ V, ∑ w, mass (responseMatrix C Q d U j w * HaarX.x o V) ∂unitaryHaarMeasure) =
      discrepancy C Q d U j := by
  rw [integral_finsetSum _ (fun w _ => HaarX.first_integrable o (responseMatrix C Q d U j w)),
    discrepancy_sum]
  simp only [HaarX.first]
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mass_abs,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [responseMatrix,Matrix.of_apply,bell_norm,div_eq_inv_mul,ket_sum,mul_sum]

theorem bell_input_identity :
    (∫ V, ∑ j, ∑ w,
      mass (responseMatrix C Q d U j w * HaarX.x o V) ∂unitaryHaarMeasure) =
      ∑ j, discrepancy C Q d U j := by
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun w _ =>
    HaarX.first_integrable o (responseMatrix C Q d U j w))]
  exact Finset.sum_congr rfl fun j _ => input_mean C Q d U j o

end QuantumSwitch.Accuracy.Allocation.Test.HaarPhase
