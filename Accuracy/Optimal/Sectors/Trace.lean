import Accuracy.Optimal.Sectors.BoxOrder

/-! # Trace bounds for rank-one and off-diagonal changes -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

namespace Second

open Gaussian
variable {g : CMatrix (Data k)} {c : Bit} {w : Data k → ℂ}

def total (c : Bit) (M : CMatrix (Data k)) := (∑ i, M (c,i) (c,i)).re

theorem mass_left (V : Basis k) (g : CMatrix (Data k)) (c : Bit) :
    mass (V.val*g) c = total c (gᴴ*g) := by
  have hv : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  rw [← Complex.ofReal_re (mass _ _),mass_trace,Matrix.conjTranspose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc V.valᴴ,hv,Matrix.one_mul]
  rfl

theorem total_add (c : Bit) (A B : CMatrix (Data k)) :
    total c (A+B) = total c A + total c B := by
  simp [total,Finset.sum_add_distrib]

theorem total_smul (c : Bit) (r : ℝ) (B : CMatrix (Data k)) :
    total c (r • B) = r * total c B := by
  simp only [total,Matrix.smul_apply,Complex.real_smul,← Finset.mul_sum,Complex.re_ofReal_mul]

theorem total_one (c : Bit) : total (k:=k) c 1 = k := by simp [total]

theorem total_ray (c : Bit) (hw : weight w = 1) : total c (ray w) ≤ 1 := by
  have he : ∑ i, ray w (c,i) (c,i) = overlap (fun i => w (c,i)) (fun i => w (c,i)) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [total,he,overlap_self,Complex.ofReal_re,← hw,weight_prod w]
  exact Finset.single_le_sum (f := fun a => weight fun i => w (a,i))
    (fun _ _ => weight_nonneg _) (Finset.mem_univ c)

theorem total_same (u : Axes k) (a : Bit) : total c (u.line a a) ≤ 1 :=
  total_ray c (u.axis_norm a)

theorem total_cross (u : Axes k) {a b : Bit} (hne : a ≠ b) :
    total c (u.line a b) = 0 := by
  have he : ¬(c = a ∧ c = b) := fun h => hne (h.1.symm.trans h.2)
  simp [total,Axes.line_entry,he]

theorem mass_ray (V : Basis k) (hw : weight w = 1) (c : Bit) :
    mass (V.val * tilt w) c ≤ k + 3 := by
  rw [mass_left,tilt_gram hw,total_add,total_one,total_smul]
  linarith only [total_ray c hw]

theorem mass_radial (V : Basis k) (u : Axes k) (a : Bit) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (c : Bit) : mass (V.val * u.radial a r) c ≤ k + 3*r := by
  rw [mass_left,u.radial_gram,total_add,total_one,total_smul]
  have he := mul_le_mul_of_nonneg_left (total_same (c:=c) u a) (show 0 ≤ 2*r+r^2 by positivity)
  nlinarith only [he,mul_le_mul_of_nonneg_left hr' hr]

theorem mass_shear (V : Basis k) (u : Axes k) {a b : Bit} (hne : a ≠ b) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (c : Bit) :
    mass (V.val * u.tilt a b r) c ≤ k + 5*r^2 := by
  rw [mass_left,u.tilt_gram r hne]
  simp only [total_add,total_one,total_smul,total_cross u hne,total_cross u hne.symm,mul_zero,
    add_zero]
  have ha := mul_le_mul_of_nonneg_left (total_same (c:=c) u a)
    (show 0 ≤ 3*r^2+r^4 by positivity)
  have hb := mul_le_mul_of_nonneg_left (total_same (c:=c) u b) (sq_nonneg r)
  have hc := pow_le_pow_of_le_one hr hr' (by decide : 2 ≤ 4)
  linarith only [ha,hb,hc]

end Second

end QuantumSwitch.Accuracy.Optimal.Sectors
