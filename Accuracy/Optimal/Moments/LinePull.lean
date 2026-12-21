import Accuracy.Optimal.Moments.FramePull
import Accuracy.Optimal.Moments.ArrayForm
import Accuracy.Optimal.Moments.Plane

/-! # A rank-one change of the common output frame -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments
open QIT Matrix Lower Lower.Frame
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Axes

variable {k : ℕ} (u : Axes k) (X : Register)

def useDir (c : Bit) : Matrix (Fin k × X) X ℂ :=
  Matrix.of fun p x => if p.2 = x then conj (u.dir c p.1) else 0

theorem useDir_bound (c : Bit) : Bound 1 (u.useDir X c) := by
  intro v
  have he (i : Fin k) : (fun x => (u.useDir X c *ᵥ v) (i,x)) = conj (u.dir c i) • v := by
    funext x
    simp [useDir,Matrix.mulVec,dotProduct,ite_mul]
  rw [weight_prod]
  simp_rw [he,weight_scale,Complex.norm_conj]
  rw [← Finset.sum_mul]
  exact congrArg (fun a => a * weight v) (u.unit c) |>.le

end Axes

namespace Slot

variable {k : ℕ} {X Y : Register} (S : Slot k X Y) (u : Axes k)

theorem pull_line (c e : Bit) :
    S.pull (u.line c e) =
      (u.useDir X c)ᴴ * ((S.batch c)ᴴ * S.batch e) * u.useDir X e := by
  ext x y
  rw [pull_def,Matrix.mul_apply]
  simp only [Matrix.sum_apply,Fintype.sum_prod_type,Axes.line_entry,ite_and,
    Matrix.smul_apply,smul_eq_mul,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [S.pull_hit_entry c e]
  conv_rhs => simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Axes.useDir,Matrix.of_apply,apply_ite star,star_zero,starRingEnd_apply,star_star,
    ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.sum_const_zero,Finset.sum_ite_irrel,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,starRingEnd_apply,Fintype.sum_prod_type]
  ring

variable {S} {A z : ℝ}

theorem Local.line (h : S.Local A z) (c : Bit) (ha : 0 ≤ A) :
    Bound ((A/k)^2) (S.pull (u.line c c)) := by
  have hb := h.fresh c
  have hc := u.useDir_bound X c
  rw [pull_line]
  have hg := Bound.comp hb (hb.adjoint (by positivity)) (by positivity)
  simpa only [mul_one,one_mul,sq] using hc.comp
    (hg.comp (hc.adjoint (by norm_num)) (by norm_num)) (by positivity)

theorem Local.crossLine (h : S.Local A z) {c e : Bit} (hne : c ≠ e) :
    Bound ((A*z/k)^2) (S.pull (u.line c e)) := by
  rw [pull_line]
  simpa only [mul_one,one_mul] using (u.useDir_bound X e).comp
    ((h.cross hne).comp ((u.useDir_bound X c).adjoint (by norm_num)) (by norm_num))
      (by positivity)

end Slot
end QuantumSwitch.Accuracy.Optimal.Moments
