import Accuracy.Lower.Frame.Returned
import Accuracy.Lower.Frame.VectorD

/-!
# Derivative of the correct-output projection

The off-diagonal generator gives a single map between the two
orthogonal physical frame images. Composing it with the selected
projection on the left or right recovers the same map.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {k n : ℕ} {C : Protocol k n}

def bridge (b : Bit) (V : Basis k) (c d : Bit) (p : Pair k) : CMatrix (Visible k) :=
  Q b V c * returned (unitEntry p) * (Q b V d)ᴴ

theorem bridge_apply (b : Bit) (V : Basis k) (c d : Bit) (p : Pair k) (x y : Visible k) :
    bridge b V c d p x y = physical b V c p.1 x * conj (physical b V d p.2 y) := by
  simp [bridge, Matrix.mul_apply, Q, slot, returned, unitEntry, Fintype.sum_prod_type,
    Prod.ext_iff, ite_and, ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]

theorem bridge_adjoint (b : Bit) (V : Basis k) (c d : Bit) (p : Pair k) :
    (bridge b V c d p)ᴴ = bridge b V d c p.swap := by
  ext x y
  simp [bridge_apply, mul_comm]

theorem proj_apply (b : Bit) (V : Basis k) (c : Bit) (x y : Visible k) :
    proj b V c x y = ∑ i, physical b V c i x * conj (physical b V c i y) := by
  simp [proj, Matrix.mul_apply, Q, slot, Fintype.sum_prod_type, ite_and,
    apply_ite (starRingEnd ℂ)]

theorem proj_zero (b : Bit) (V : Basis k) {c d : Bit} (hcd : c ≠ d) :
    proj b V c * proj b V d = 0 := by
  rw [proj, proj, Matrix.mul_assoc, ← Matrix.mul_assoc (Q b V c)ᴴ, Q_pair, ite_eq_right hcd,
    Matrix.zero_mul, Matrix.mul_zero]

variable [NeZero k]

theorem physical_derivative (b : Bit) {c d : Bit} (hcd : c ≠ d) (i j a : Fin k) (x : Visible k) :
    Haar.HasD (c,i) (d,j) (fun V : Basis k => physical b V c a x)
      (fun _ => 0) (fun V => if i = a then physical b V d j x else 0) := by
  by_cases hb : x.1 = b
  · by_cases hx : x.2.1 = 2
    · simpa [physical, hb, out, hx, column, Ne.symm hcd] using
        Haar.HasD.entry (c,i) (d,j) x.2.2 (c,a)
    · simp [physical,hb,out,hx]
      exact Haar.HasD.const _ _ _
  · simp [physical,hb]
    exact Haar.HasD.const _ _ _

theorem proj_derivative (b : Bit) {c d : Bit} (hcd : c ≠ d) (p : Pair k) (x y : Visible k) :
    Haar.HasD (c,p.1) (d,p.2) (fun V : Basis k => proj b V c x y)
      (fun V => -bridge b V c d p x y) (fun V => bridge b V d c p.swap x y) := by
  simp only [proj_apply]
  have h := Haar.HasD.sum Finset.univ fun a _ =>
    (physical_derivative b hcd p.1 p.2 a x).mul
      (physical_derivative b hcd p.1 p.2 a y).conj
  apply h.congr <;> intro V <;>
    simp [bridge_apply, apply_ite (starRingEnd ℂ), mul_ite, ite_mul]

def inFrame (C : Protocol k n) (b : Bit) (V : Basis k) (c : Bit) :=
  outMap C (Private k) (Fin k) (proj b V c)

theorem inFrame_derivative (b : Bit) {c d : Bit} (hcd : c ≠ d) (p : Pair k)
    {f g h : Basis k → State C} (hf : VectorD (c,p.1) (d,p.2) f g h) :
    VectorD (c,p.1) (d,p.2) (fun V => inFrame C b V c (f V))
      (fun V => inFrame C b V c (g V) -
        outMap C (Private k) (Fin k) (bridge b V c d p) (f V))
      (fun V => inFrame C b V c (h V) +
        outMap C (Private k) (Fin k) (bridge b V d c p.swap) (f V)) := by
  rintro ⟨r,q,a,x⟩
  have hd := Haar.HasD.sum (Finset.univ (α := Visible k)) fun y _ =>
    (proj_derivative b hcd p x y).mul (hf (r,q,a,y))
  apply hd.congr <;> intro V <;>
    simp only [inFrame, outMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.add_apply,
      Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg] <;> rw [add_comm]

end QuantumSwitch.Accuracy.Lower.Frame
