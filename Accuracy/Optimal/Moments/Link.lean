import Accuracy.Optimal.Moments.Balance

/-! # Pairing a spectator array with a generator matrix -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def link {X Y : Type} (E : Fin k → Fin k → Matrix Y X ℂ) (R : Fin k → Fin k → CMatrix H) :=
  ∑ i, ∑ j, E i j ⊗ₖ R i j

def WordAct.band (R : WordAct (Data k) H) (c e : Bit) (i j : Fin k) := R.unit (c,i) (e,j)

omit [Fintype H] [DecidableEq H] in
theorem link_adj (E : Fin k → Fin k → Matrix Y X ℂ) (R : Fin k → Fin k → CMatrix H) :
    (link E R)ᴴ = link (fun i j => (E j i)ᴴ) (fun i j => (R j i)ᴴ) := by
  simp only [link,Matrix.conjTranspose_sum,Matrix.conjTranspose_kronecker]
  rw [Finset.sum_comm]

theorem link_left {W V U : Type} [Fintype V] (L : Matrix W V ℂ)
    (E : Fin k → Fin k → Matrix V U ℂ) (R : Fin k → Fin k → CMatrix H) :
    spect H L * link E R = link (fun i j => L * E i j) R := by
  simp only [spect,link,Matrix.mul_sum,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem link_right {W V U : Type} [Fintype V] (L : Matrix V U ℂ)
    (E : Fin k → Fin k → Matrix W V ℂ) (R : Fin k → Fin k → CMatrix H) :
    link E R * spect H L = link (fun i j => E i j * L) R := by
  simp only [spect,link,Matrix.sum_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one]

def matrixUnits (X : Register) (i j : Fin k) : CMatrix (more k X) :=
  Matrix.single i j (1:ℂ) ⊗ₖ (1 : CMatrix X)

omit [Fintype H] [DecidableEq H] in
theorem link_entry (X : Register) (R : Fin k → Fin k → CMatrix H)
    (i j : Fin k) (x y : X) (u v : H) :
    link (matrixUnits X) R ((i,x),u) ((j,y),v) = (1 : CMatrix X) x y * R i j u v := by
  simp [link,matrixUnits,Matrix.sum_apply,Matrix.single_apply,ite_and,ite_mul,
    Finset.sum_ite_irrel]

theorem WordAct.link_tower (R : WordAct (Data k) H) (c e : Bit) (X : Register) :
    link (matrixUnits X) (R.band c e) = R.tower X c e false := by
  ext ⟨⟨i,x⟩,u⟩ ⟨⟨j,y⟩,v⟩
  rw [link_entry]
  rfl

theorem link_grid (C : Couple k H) (hl : 1 ≤ ℓ) (s : Bool) (c e : Bit)
    (E : Fin k → Fin k → CMatrix Y)
    (L M : Matrix Y (more k X) ℂ) (hL : Bound 1 L) (hM : Bound 1 M)
    (he : ∀ i j, E i j = L * matrixUnits X i j * Mᴴ) :
    Product (C.alphabet hl) 1 (price k ℓ c e) (link E ((C.side s).band c e)) := by
  have h₁ := Product.single (A := C.alphabet hl) (Y := Y) (X := more k X) L zero_le_one
    (by simpa using hL)
  have h₂ := Product.single (A := C.alphabet hl) (Y := Y) (X := more k X) M zero_le_one
    (by simpa using hM)
  have ht := (h₁.mul (C.gridProduct hl X s c e false)).mul h₂.adj
  rw [one_mul,mul_one,← WordAct.link_tower,spect_adj,link_left,link_right] at ht
  rw [show E = fun i j => L * matrixUnits X i j * Mᴴ from funext fun i => funext (he i)]
  exact ht

end QuantumSwitch.Accuracy.Optimal.Moments
