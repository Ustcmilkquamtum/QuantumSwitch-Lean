import Accuracy.Allocation.Physical.RawMass

/-! # The erasure subchannel is p times a trace-nonincreasing map -/

noncomputable section
namespace QuantumSwitch.Accuracy.Allocation.Factorial

open Matrix QIT Score Physical Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I] {T : Register}
    (C : Layout I T) {p : ℝ} (Z : CMatrix (Pair I))

def allMap (p : ℝ) := MatrixMap.ofKraus (kraus C p Z)

def eraseMap (p : ℝ) := MatrixMap.ofKraus (erased C p Z)

theorem erase_sub (p : ℝ) : (allMap C Z p - eraseMap C Z p).IsCompletelyPositive := by
  have he : allMap C Z p - eraseMap C Z p = Comb.lift (idle C p) := by
    apply LinearMap.ext
    intro X
    simp only [allMap,eraseMap,LinearMap.sub_apply,Comb.lift_apply,MatrixMap.ofKraus,
      LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_option,kraus,add_sub_cancel_right]
  rw [he]
  exact MatrixMap.ofKraus_completelyPositive _

theorem erase_scale (hp : 0 ≤ p) (x : Letter I) :
    erased C p Z x = (Real.sqrt p:ℂ) • erased C 1 Z x := by
  rw [erased,erased,emit,emit,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_comm (Real.sqrt p:ℂ)]
  apply congrArg (fun m => L Z x a • m)
  rw [base,base,Matrix.smul_single,smul_eq_mul,← Complex.ofReal_mul,
    ← Real.sqrt_mul hp,mul_one_div]

theorem pair_scale (A X : CMatrix T) (r : ℝ) :
    ((r:ℂ) • A) * X * ((r:ℂ) • A)ᴴ = ((r^2:ℝ):ℂ) • (A * X * Aᴴ) := by
  rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_pow,sq]

theorem erase_scaled (hp : 0 ≤ p) : eraseMap C Z p = (p:ℂ) • eraseMap C Z 1 := by
  apply LinearMap.ext
  intro X
  simp only [eraseMap,MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [erase_scale C Z hp,pair_scale,Real.sq_sqrt hp]

theorem weighted_active (p : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    active C p Z 1 (Real.sqrt (1+t)) = allMap C Z p + (t:ℂ) • eraseMap C Z p := by
  apply LinearMap.ext
  intro X
  simp only [active,allMap,eraseMap,MatrixMap.ofKraus,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.add_apply,LinearMap.smul_apply,Fintype.sum_option,subKraus,kraus,
    Complex.ofReal_one,one_smul,pair_scale,Real.sq_sqrt (by positivity : 0 ≤ 1+t),
    Complex.ofReal_add,add_smul,Finset.sum_add_distrib,Finset.smul_sum,add_assoc]

variable [Nonempty I]

theorem all_tp (hp : 0 ≤ p) (hp' : p ≤ 1) (hz : ‖Z‖ ≤ 1/2) :
    (allMap C Z p).IsTracePreserving :=
  (channel _ (normalized C hp hp' hz)).tracePreserving

end QuantumSwitch.Accuracy.Allocation.Factorial
