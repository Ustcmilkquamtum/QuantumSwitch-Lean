import Accuracy.Optimal.Sectors.Square

/-! # The two quadratic blocks as products of priced columns and rows -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Sectors

open QIT Matrix Lower Lower.Frame Shared Moments
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k n q m : ℕ} {X Y Z : Register} {L : Layers} {A T ℓ t z : ℝ}
  {H : Type} [Fintype H] [DecidableEq H]

variable {B : Alphabet H} {a : ℝ}

def insert (X : Register) (j : Fin k) : Matrix (more k X) X ℂ :=
  Matrix.of fun p x => if p.1 = j then (1 : CMatrix X) p.2 x else 0

theorem insert_bound (X : Register) (j : Fin k) : Bound ((1:ℝ)^2) (insert X j) := by
  intro v
  have hu : (insert X j) *ᵥ v = fun p => if p.1 = j then v p.2 else 0 := by
    funext ⟨i,x⟩
    by_cases h : i = j <;> simp [Matrix.mulVec,dotProduct,insert,h,Matrix.one_apply,ite_mul]
  rw [hu,weight,Fintype.sum_prod_type,Finset.sum_eq_single j]
  · simp [weight]
  · intro i _ hi; simp [hi]
  · simp

theorem insert_tile (D : Op H (more k X) (more k X)) (i j : Fin k) :
    (spect H (insert X i))ᴴ * D * spect H (insert X j) = tile (X := X) (Y := X) D i j := by
  ext ⟨x,h⟩ ⟨y,g⟩
  simp [Matrix.mul_apply,spect,insert,Matrix.one_apply,tile,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,apply_ite (starRingEnd ℂ),ite_mul,mul_ite,Finset.sum_ite_irrel]

theorem tile_cost {D : Op H (more k X) (more k X)} (hd : Product B n a D) (i j : Fin k) :
    Product B n a (tile (X := X) (Y := X) D i j) := by
  have hp (z : Fin k) := Product.single (A := B) (X := X) (Y := more k X) _
    zero_le_one (insert_bound X z)
  rw [← insert_tile]
  simpa only [zero_add,add_zero,one_mul,mul_one] using (((hp i).adj.mul hd).mul (hp j))

def fee (k : ℕ) (b : Bool) (ℓ : ℝ) := (if b then (k:ℝ) else 1) * (k*ℓ)^2

theorem square_cost (C : Couple k H) (hl : 1 ≤ ℓ) (X : Register)
    (b : Bool) {c e : Bit} (hne : c ≠ e) :
    Product (C.alphabet hl) 2 (fee k b ℓ) (liftOp X (square (C.side b) c e)) := by
  cases b
  · have hp := Product.atom (A := C.alphabet hl) (Couple.Array.col X c e)
    rw [square_column]
    simpa only [price,den,ite_eq_right hne,fee,Bool.false_eq_true,ite_false,one_mul,sq] using
      hp.adj.mul hp
  have hp := Product.atom (A := C.alphabet hl) (Couple.Array.grid X true c e false)
  have he := Product.sum (w := fun _ : Fin k => price k ℓ c e * price k ℓ c e)
    Finset.univ (fun j _ => tile_cost (X := X) (hp.adj.mul hp) j j)
  rw [square_tower]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,price,
    den,ite_eq_right hne,fee,ite_true,sq] using he

theorem power_cost {D : Op H X X} (h : Product B n a D) (m : ℕ) :
    Product B (n*m) (a^m) (D^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero,mul_zero]; exact Product.id _
  | succ m ih => rw [pow_succ,pow_succ,Nat.mul_succ]; exact ih.mul h

end QuantumSwitch.Accuracy.Optimal.Sectors
