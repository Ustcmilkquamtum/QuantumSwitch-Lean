import Accuracy.Optimal.Moments.Perturb

/-! # The counterterm on the selected memory -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

theorem counterterm {f g j b r s u v w δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hj : |j| ≤ u) (hb : |b| ≤ v) (hr : |r| ≤ w) (hs : |s| ≤ w)
    (hg : g = f+j+r) :
    (1-δ)*(f+(j+b)+s) - g ≤ -δ*f + (δ*u+v+2*w) := by
  have hw := (abs_nonneg _).trans hs
  have hv := (abs_nonneg _).trans hb
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hj).1 hd
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (by linarith : 0 ≤ 1-δ)
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 (by linarith : 0 ≤ 1-δ)
  linarith only [hg,h₁,h₂,h₃,(abs_le.mp hr).1,mul_nonneg hd hw,mul_nonneg hd hv]

def charge (n : ℕ) (D a b δ : ℝ) :=
  δ*(n*(4*D*a)) + n*(4*D*b) + 2*(n*(4*D*a))^2

variable {A : Alphabet H} {P : CMatrix H} {D W δ : ℝ} {v : X × H → ℂ}

theorem Prepared.counter (h : Prepared A P v k m D W) {J K F : Op H X X}
    (hJ : Product A 1 a J) (hF : Product A 1 b F) (hall : Product A 1 a (J+(K+F)))
    (hj : Jᴴ = J) (he : (J+(K+F))ᴴ = J+(K+F))
    (hK : energy (linearPart (liftOp X P) K n) v = 0) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hs : n*(4*D*a) ≤ 1/2) (hn : 0 < n) (hn' : n ≤ m+m) :
    (1-δ)*energy ((liftOp X P + (J+(K+F)))^n) v -
      energy ((liftOp X P + J)^n) v ≤
      -δ*energy (liftOp X P ^n) v + charge n D a b δ*W^2 := by
  rw [vary,energy_add,energy_add,linear_add,linear_add _ K F,energy_add _ (_+_)]
  have ht := h.rest hall he hs hn hn'
  rw [energy_add (linearPart _ K _) _,hK,zero_add,charge,add_mul,add_mul,mul_assoc δ,mul_assoc 2]
  exact counterterm hd hd' (h.first hJ hn hn') (h.first hF hn hn') (h.rest hJ hj hs hn hn') ht
    (by rw [vary,energy_add,energy_add])

end QuantumSwitch.Accuracy.Optimal.Moments
