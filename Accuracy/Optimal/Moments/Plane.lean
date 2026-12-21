import Accuracy.Optimal.Moments.Shear
import Accuracy.Optimal.Shared.Damping

/-! # A pair of unit directions inside the two visible groups -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Axes
open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped Matrix.Norms.L2Operator ComplexConjugate MatrixOrder ComplexOrder

variable {k : ℕ} (u : Axes k)

def axis (c : Bit) (a : Data k) := if a.1 = c then u.dir c a.2 else 0

def line (c e : Bit) : CMatrix (Data k) := vecMulVec (u.axis c) (star (u.axis e))

theorem axis_norm (c : Bit) : weight (u.axis c) = 1 := by
  simp [weight,Fintype.sum_prod_type,axis,apply_ite norm,Finset.sum_ite_irrel]
  exact u.unit c

theorem axis_pair (c e : Bit) :
    star (u.axis c) ⬝ᵥ u.axis e = if c = e then 1 else 0 := by
  by_cases h : c = e
  · subst e
    simp only [ite_true]
    exact (overlap_self _).trans (by rw [u.axis_norm,Complex.ofReal_one])
  simp [dotProduct,Fintype.sum_prod_type,axis,apply_ite star,ite_mul,Finset.sum_ite_irrel,h,Ne.symm h]

theorem line_entry (c e : Bit) (i j : Data k) :
    u.line c e i j = if i.1 = c ∧ j.1 = e then u.dir c i.2 * conj (u.dir e j.2) else 0 := by
  simp [line,vecMulVec,axis,ite_and,apply_ite (starRingEnd ℂ),ite_mul,mul_ite]
  by_cases h : i.1 = c <;> simp [h]

theorem line_mul (a b c e : Bit) :
    u.line a b * u.line c e = if b = c then u.line a e else 0 := by
  rw [line,line,Matrix.vecMulVec_mul_vecMulVec,axis_pair]
  split <;> simp [line]

@[simp] theorem line_adj (a b : Bit) : (u.line a b)ᴴ = u.line b a := by
  rw [line,line,Matrix.conjTranspose_vecMulVec,star_star]

theorem line_bound (a b : Bit) : Bound 1 (u.line a b) := by
  intro v
  have he : u.line a b *ᵥ v = overlap (u.axis b) v • u.axis a := by
    funext i
    simp only [line,Matrix.mulVec,vecMulVec,dotProduct,overlap,
      Matrix.of_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,starRingEnd_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,weight_scale,u.axis_norm,mul_one]
  exact (overlap_sq (u.axis b) v).trans_eq (by rw [u.axis_norm])

theorem line_norm [NeZero k] (a b : Bit) : ‖u.line a b‖ ≤ 1 := by
  have hp : u.line b b ≤ 1 := ray_le_one ((u.axis_norm b).le)
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one
    (ray_nonneg (u.axis b))).mpr (by rw [Algebra.algebraMap_eq_smul_one,one_smul]; exact hp)
  have h : ‖(u.line a b)ᴴ * u.line a b‖ ≤ 1 := by
    rw [line_adj,line_mul,ite_eq_left rfl]
    exact hn
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg (u.line a b)]

theorem line_off {a b : Bit} (h : a ≠ b) (i j : Data k) (hij : i.1 = j.1) :
    u.line a b i j = 0 := by
  rw [line_entry,ite_eq_right]
  rintro ⟨hi,hj⟩
  exact h (hi.symm.trans (hij.trans hj))

theorem line_det {a b : Bit} (h : a ≠ b) (r : ℝ) :
    (1+r • u.line a b).det = 1 := by
  rw [line,vecMulVec_eq Unit,← Matrix.smul_mul,Matrix.det_one_add_mul_comm,
    Matrix.det_unique,Matrix.add_apply,Matrix.one_apply_eq,Matrix.mul_smul,Matrix.smul_apply]
  change 1 + r • (star (u.axis b) ⬝ᵥ u.axis a) = 1
  rw [axis_pair,ite_eq_right (Ne.symm h),smul_zero,add_zero]

end QuantumSwitch.Accuracy.Optimal.Moments.Axes
