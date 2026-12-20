import Accuracy.Lower.Encoded.Program.Failure

/-!
# Two Bell contractions in either definite order
-/

namespace QuantumSwitch.Accuracy.Lower.Rare.Encoded

open QuantumSwitch.Accuracy.Lower
open QuantumSwitch.Accuracy.Lower.Frame
open Function QIT Matrix
open scoped ComplexConjugate Kronecker Matrix.Norms.L2Operator

noncomputable section

variable {I X Y I' X' Y' : Type} [Fintype I] [Fintype X] [Fintype Y]
  [Fintype I'] [Fintype X'] [Fintype Y'] {a : ℝ}

theorem Limited.of_stacked {A : I → Matrix Y X ℂ} (h : Bound a (stack A)) : Limited a A := by
  intro u
  have hh := h u
  rw [weight_prod] at hh
  exact hh

theorem Limited.permute {A : I → Matrix Y X ℂ} (h : Limited a A)
    (i : I' ≃ I) (x : X' ≃ X) (y : Y' ≃ Y) :
    Limited a (fun j => Matrix.of fun b c => A (i j) (y b) (x c)) :=
  Limited.of_stacked (h.stacked.permute x (Equiv.prodCongr i y))

namespace Ports

variable {T H : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]

def entry (A : Matrix T (T × H) ℂ) (w : H) : CMatrix T :=
  Matrix.of fun y x => A y (x,w)

def serial (A : I → Matrix T (T × H) ℂ) (p : I × I) : Matrix T (T × H × H) ℂ :=
  Matrix.of fun y x => (entry (A p.2) x.2.2 * entry (A p.1) x.2.1) y x.1

def exchange (T H : Type) : T × H × H ≃ T × H × H :=
  Equiv.prodCongr (Equiv.refl T) (Equiv.prodComm H H)

def ordered (A : I → Matrix T (T × H) ℂ) (b : Bit) :
    I × I → Matrix T (T × H × H) ℂ :=
  if b = 0 then serial A else
    (fun p => Matrix.of fun y x => serial A p.swap y (exchange T H x))

omit [DecidableEq T] in
theorem serial_size {A : I → Matrix T (T × H) ℂ} (h : Limited a A) (ha : 0 ≤ a) :
    Limited (a^2) (serial A) := by
  have he (p : I × I) : serial A p = Matrix.of fun y x =>
      (A p.2 * (A p.1 ⊗ₖ (1 : CMatrix H))) y ((x.1,x.2.1),x.2.2) := by
    ext y ⟨x,i,j⟩
    simp [serial,entry,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  rw [funext he,sq]
  exact (h.extend.sequence h ha).permute (Equiv.refl _)
    (Equiv.prodAssoc T H H).symm (Equiv.refl _)

omit [DecidableEq T] in
theorem ordered_size {A : I → Matrix T (T × H) ℂ} (h : Limited a A) (ha : 0 ≤ a) (b : Bit) :
    Limited (a^2) (ordered A b) := by
  rw [ordered]
  split
  · exact serial_size h ha
  · exact (serial_size h ha).permute (Equiv.prodComm I I) (exchange T H) (Equiv.refl _)

end Ports

end

end QuantumSwitch.Accuracy.Lower.Rare.Encoded
