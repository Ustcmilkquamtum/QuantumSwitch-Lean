import Accuracy.Optimal.Moments.Sign

/-! # Covariance of the memory potential under grouping signs -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

open MeasureTheory
set_option synthInstance.maxSize 1024

namespace Parity
variable {k n q : ℕ} {X Y : Register} {A r : ℝ} {c e : Bit}
  (I : Finset (Fin q)) (s : Fin q)

def rotate (A : CMatrix (Release k)) : CMatrix (Release k) :=
  Matrix.of fun v w => star (phase I s v) * A v w * phase I s w

theorem rotate_unit (u : Axes k) (i j : Data k) :
    rotate I s (u.unitOp i j) =
      (star (sign I s i.1)*sign I s j.1) • u.unitOp i j := by
  have he (v : Release k) (a : Data k) : star (phase I s v) * u.embed v a =
      star (sign I s a.1) * u.embed v a := by
    cases v with
    | none => simp
    | some p =>
      by_cases h : (p.1,p.2.2) = a
      · subst a; rfl
      rw [show u.embed (some p) a = 0 from ite_eq_right h,mul_zero,mul_zero]
  ext v w
  have hw := congrArg star (he w j)
  simp only [star_mul',star_star] at hw
  simp only [rotate,Matrix.of_apply,Axes.unitOp_entry,Matrix.smul_apply,smul_eq_mul,
    starRingEnd_apply]
  calc
    _ = (star (phase I s v)*u.embed v i)*(phase I s w*star (u.embed w j)) := by ring
    _ = _ := by rw [he,hw]; ring

theorem rotate_select (u : Axes k) (η : ℝ) :
    rotate I s (1 + η • u.select) = 1 + η • u.select := by
  have h (i : Data k) : rotate I s (u.unitOp i i) = u.unitOp i i := by
    rw [rotate_unit,sign_unit,one_smul]
  have ht : u.select = ∑ i, u.unitOp i i := by
    rw [← u.place_one,u.place_units]
    simp [Matrix.one_apply,ite_smul]
  ext v w
  have hh : star (phase I s v) * u.select v w * phase I s w = u.select v w := by
    rw [ht,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun B => B v w) (h i)
  have h₁ : star (phase I s v) * (1 : CMatrix (Release k)) v w * phase I s w =
      (1 : CMatrix (Release k)) v w := by
    by_cases hv : v = w
    · subst w; rw [Matrix.one_apply_eq,mul_one,phase_unit]
    simp [hv]
  simp only [rotate,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,mul_add,add_mul,
    h₁,mul_smul_comm,smul_mul_assoc,hh]


end Parity

end QuantumSwitch.Accuracy.Optimal.Moments
