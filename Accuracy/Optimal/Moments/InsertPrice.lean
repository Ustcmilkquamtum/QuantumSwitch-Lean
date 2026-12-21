import Accuracy.Optimal.Moments.Stack

/-! # A diagonal derivative and the price of its spectator swaps -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

variable (C : Couple k H) (X : Register) (c₀ : Bit) (J : Fin k → Fin k → CMatrix X)

def repeatGen (i j : Fin k) : CMatrix (more k X) :=
  (1 : CMatrix (Fin k)) ⊗ₖ J i j

theorem repeat_bound (h : Bound ((n:ℝ)^2) (stack J)) :
    Bound ((n:ℝ)^2) (stack (repeatGen X J)) := by
  have he : stack (repeatGen X J) =
      ((1 : CMatrix (Fin k)) ⊗ₖ stack J).submatrix (swapIndex X) (swapIndex X) := by
    ext ⟨i,a,x⟩ ⟨j,b,y⟩
    rfl
  rw [he]
  exact h.tensor_left.permute (swapIndex X) (swapIndex X)

def insertion : Op H (twice k X) (twice k X) :=
  (Fintype.card (Data k) : ℂ) • (1 : CMatrix (twice k X × H)) +
    (spect H (stack (repeatGen X J)) + (C.side true).tower (more k X) c₀ c₀ true)

theorem insertion_tile (i j : Fin k) :
    tile (Y := more k X) (X := more k X) (insertion C X c₀ J) i j =
      ((Fintype.card (Data k):ℂ)*delta (c₀,i) (c₀,j)) • (1 : CMatrix (more k X × H)) +
      (spect H (repeatGen X J j i) + liftOp (more k X) ((C.side true).unit (c₀,j) (c₀,i))) := by
  ext ⟨⟨b,x⟩,u⟩ ⟨⟨a,y⟩,v⟩
  by_cases h : i = j <;> simp [tile,insertion,WordAct.tower,turn,stack,spect,liftOp,
    Matrix.one_apply,delta,h]

def insertPrice (k : ℕ) (ℓ : ℝ) := 4*(k*ℓ^2)

theorem insertPrice_nn (k : ℕ) (ℓ : ℝ) : 0 ≤ insertPrice k ℓ := by unfold insertPrice; positivity

theorem insertion_price (hl : 1 ≤ ℓ) (hn : n ≤ k) (hj : Bound ((n:ℝ)^2) (stack J)) :
    Product (C.alphabet hl) 1 (insertPrice k ℓ) (insertion C X c₀ J) := by
  have ha := ((Product.id (A := C.alphabet hl) (twice k X)).scale
    (Fintype.card (Data k):ℂ)).pad
  have hb := (Product.single (A := C.alphabet hl) (X := twice k X) (Y := twice k X) _
    (Nat.cast_nonneg n) (repeat_bound X J hj)).pad
  have hc := Product.atom (A := C.alphabet hl) (Couple.Array.grid (more k X) true c₀ c₀ true)
  apply (ha.plus (hb.plus hc)).enlarge
  have hx : (n:ℝ) ≤ k := by exact_mod_cast hn
  have hy := le_mul_of_one_le_right (Nat.cast_nonneg k : (0:ℝ) ≤ k) (one_le_pow₀ hl (n := 2))
  simp [Data,Bit,price,den,insertPrice]
  linarith

end QuantumSwitch.Accuracy.Optimal.Moments
