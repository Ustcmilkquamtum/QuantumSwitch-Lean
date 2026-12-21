import Accuracy.Optimal.Moments.LinePull
import Accuracy.Optimal.Moments.Tilts

/-! # Relative increase under a two-direction tilt -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Slot

open QIT Matrix Lower Lower.Frame
open scoped Kronecker ComplexConjugate MatrixOrder ComplexOrder

variable {k : ℕ} {X Y : Register} (S : Slot k X Y)

def Gain (b : ℝ) (B : CMatrix (Data k)) : Prop :=
  ∀ v, energy (S.pull B) v ≤ b * weight v

variable {S} {b d r A z : ℝ} {B D : CMatrix (Data k)}

theorem Gain.of_bound (hb : 0 ≤ b) (h : Bound (b^2) (S.pull B)) : S.Gain b B :=
  fun v => (Complex.re_le_norm _).trans (pair_bound hb h v)

theorem Gain.mono (h : S.Gain b B) (hd : b ≤ d) : S.Gain d B :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hd (weight_nonneg _))

theorem Gain.add (h : S.Gain b B) (g : S.Gain d D) : S.Gain (b+d) (B+D) := by
  intro v
  rw [energy,map_add,Matrix.add_mulVec,overlap_add_right,Complex.add_re,add_mul]
  exact add_le_add (h _) (g _)

theorem Gain.scale (h : S.Gain b B) (hr : 0 ≤ r) : S.Gain (r*b) (r • B) := by
  intro v
  rw [← Complex.coe_smul,map_smul,energy,Matrix.smul_mulVec,overlap_smul_right,
    Complex.re_ofReal_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) hr

theorem Gain.plug (h : S.Gain b B) (hs : S.Isometric) (V : Basis k) (g : CMatrix (Data k))
    (he : gᴴ * g = 1 + B) : Bound (1+b) (S.plug (V.val*g)) := by
  intro v
  rw [← energy_one,energy_pull,Matrix.mul_one,S.plug_gram hs V g B he,energy,
    Matrix.add_mulVec,Matrix.one_mulVec,overlap_add_right,overlap_self,Complex.add_re,
    Complex.ofReal_re,add_mul,one_mul]
  exact add_le_add_right (h _) _

theorem Local.radial (h : S.Local A z) (ha : 0 ≤ A) (hs : S.Isometric) (V : Basis k)
    (u : Axes k) (c : Bit) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Bound (1+3*r*(A/k)) (S.plug (V.val * u.radial c r)) := by
  have g := Gain.of_bound (by positivity) (h.line u c ha)
  have he : 2*r+r^2 ≤ 3*r := by nlinarith
  exact ((g.scale (by positivity)).mono (mul_le_mul_of_nonneg_right he
    (by positivity))).plug hs V _ (u.radial_gram c r)

theorem Local.tilt (h : S.Local A z) (ha : 0 ≤ A) (hz : 0 ≤ z) (hs : S.Isometric)
    (V : Basis k) (u : Axes k) {c e : Bit} (hne : c ≠ e) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Bound (1+(5*r^2+6*r*z)*(A/k)) (S.plug (V.val * u.tilt c e r)) := by
  have g (i) := Gain.of_bound (by positivity) (h.line u i ha)
  have g' {i j : Bit} (hij : i ≠ j) := Gain.of_bound (by positivity) (h.crossLine u hij)
  have h₁ := (g c).scale (by positivity : 0 ≤ 3*r^2+r^4)
  have h₂ := (g e).scale (sq_nonneg r)
  have h₃ := (g' hne).scale (by positivity : 0 ≤ 2*r+r^3)
  have h₄ := (g' (Ne.symm hne)).scale (by positivity : 0 ≤ 2*r+r^3)
  refine ((((h₁.add h₂).add h₃).add h₄).mono ?_).plug hs V _ (u.tilt_gram r hne)
  have hh : r^2 ≤ 1 := by nlinarith
  have hd := mul_le_mul_of_nonneg_right
    (show r^4 ≤ r^2 by nlinarith [sq_nonneg r]) (show 0 ≤ A/k by positivity)
  have ho := mul_le_mul_of_nonneg_right
    (show r^3 ≤ r by nlinarith) (show 0 ≤ A*z/k by positivity)
  rw [show A*z/k = z*(A/k) by ring] at ho ⊢
  linarith only [hd,ho]

end QuantumSwitch.Accuracy.Optimal.Moments.Slot
