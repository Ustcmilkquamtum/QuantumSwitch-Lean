import Accuracy.Optimal.Moments.Boundary
import Accuracy.Optimal.Moments.Selected

/-! # Bounds on the scalar Taylor terms -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable {A : Alphabet H} {P : CMatrix H} {D W : ℝ} {v : X × H → ℂ}

namespace Prepared

theorem abs_energy (h : Prepared A P v k m D W) {T : Op H X X}
    (hT : Mixed A P D n a T) (hn : n ≤ m+m) : |energy T v| ≤ a*W^2 :=
  (Complex.abs_re_le_norm _).trans (h.form hT hn)

theorem first (h : Prepared A P v k m D W) {J : Op H X X}
    (hJ : Product A 1 b J) (hn : 0 < n) (hn' : n ≤ m+m) :
    |energy (linearPart (liftOp X P) J n) v| ≤ n*(4*D*b)*W^2 :=
  h.abs_energy (Mixed.linear hJ (zero_le_one.trans h.large) hn) hn'

theorem rest (h : Prepared A P v k m D W) {J : Op H X X}
    (hJ : Product A 1 a J) (hself : Jᴴ = J)
    (hs : n*(4*D*a) ≤ 1/2) (hn : 0 < n) (hn' : n ≤ m+m) :
    |energy (remainder (liftOp X P) J n) v| ≤ (n*(4*D*a))^2*W^2 := by
  have ht : Product A 1 a (J * spect H (1 : CMatrix X)) := by
    rw [spect_one,Matrix.mul_one]
    exact hJ
  have he := Mixed.exterior (P := P) hJ hself ht (zero_le_one.trans h.large) hs hn
  rw [spect_one,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at he
  exact h.abs_energy he hn'

theorem boundary (h : Prepared A P v k m D W) {J : Op H Y Y}
    {L : Matrix Y X ℂ} (hL : Lᴴ * L = 1) (hJ : Product A 1 a J) (hself : Jᴴ = J)
    (ht : Product A 1 t (J * spect H L))
    (hb : Product A 1 b ((spect H L)ᴴ * J * spect H L))
    (hs : n*(4*D*a) ≤ 1/2) (hn : 0 < n) (hn' : n ≤ m+m) :
    energy ((liftOp Y P + J)^n) (spect H L *ᵥ v) ≤ energy (liftOp X P ^ n) v +
      (n*(4*D*b) + (n*(4*D*t))^2)*W^2 := by
  rw [vary,energy_add,energy_add,spect_energy _ _ hL,energy_pull (linearPart _ _ _),
    move_linear,energy_pull (remainder _ _ _),add_mul,add_assoc]
  exact add_le_add_right (add_le_add (le_trans (le_abs_self _) (h.first hb hn hn'))
    (le_trans (le_abs_self _) (h.abs_energy
      (Mixed.exterior hJ hself ht (zero_le_one.trans h.large) hs hn) hn'))) _

end Prepared

end QuantumSwitch.Accuracy.Optimal.Moments
