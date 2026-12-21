import Accuracy.Optimal.Moments.Spectator

/-! # Invariance of letter price under arbitrary spectator extension -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

theorem extra_tower (R : WordAct (Data k) H) (X : Register) (c e : Bit) (r : Bool) :
    extra k (R.tower X c e r) =
      reindexOp (swapIndex X) (swapIndex X) (R.tower (more k X) c e r) := by
  ext ⟨⟨i,a,x⟩,u⟩ ⟨⟨j,b,y⟩,v⟩
  by_cases h : i = j <;>
    simp [reindexOp,extra,WordAct.tower,liftOp,swapIndex,Matrix.one_apply,h]

def rotateIndex (k : ℕ) (X : Register) : more k (twice k X) ≃ twice k (more k X) :=
  ⟨fun p => (p.2.1,p.2.2.1,p.1,p.2.2.2),fun p => (p.2.2.1,p.1,p.2.1,p.2.2.2),
    fun _ => rfl,fun _ => rfl⟩

theorem extra_column (R : WordAct (Data k) H) (X : Register) (c e : Bit) :
    extra k (R.column X c e) =
      reindexOp (rotateIndex k X) (Equiv.refl (more k X)) (R.column (more k X) c e) := by
  ext ⟨⟨i,a,b,x⟩,u⟩ ⟨⟨j,y⟩,v⟩
  by_cases h : i = j <;>
    simp [reindexOp,extra,WordAct.column,liftOp,rotateIndex,Matrix.one_apply,h]

variable {C : Couple k H} {hl : 1 ≤ ℓ} {T : Op H Y X}

theorem Couple.amplify_atom (h : (C.alphabet hl).atom a T) :
    Product (C.alphabet hl) 1 a (extra k T) := by
  change Array C ℓ a T at h
  cases h with
  | grid U s c e r =>
    rw [extra_tower]
    exact (Product.atom (A := C.alphabet hl) (Array.grid _ _ _ _ _)).reindex _ _
  | col U c e =>
    rw [extra_column]
    exact (Product.atom (A := C.alphabet hl) (Array.col _ _ _)).reindex _ _
  | row U c e =>
    rw [extra_adj,extra_column]
    exact ((Product.atom (A := C.alphabet hl) (Array.col _ _ _)).reindex _ _).adj

theorem Product.amplify (h : Product (C.alphabet hl) p a T) :
    Product (C.alphabet hl) p a (extra k T) := by
  induction h with
  | id => rw [extra_one]; exact id _
  | out _ L hb hL ih =>
    rw [extra_mul,spect,extra_tensor]
    exact ih.out _ hb hL.tensor_left
  | @push _ _ p _ _ _ _ _ hR ih =>
    rw [extra_mul,Nat.add_comm p]
    exact (Couple.amplify_atom hR).mul ih
  | @plus _ _ _ _ T R _ _ ih ig =>
    rw [show extra k (T+R) = extra k T + extra k R by
      ext i j; by_cases h : i.1.1 = j.1.1 <;> simp [extra,h]]
    exact ih.plus ig
  | @scale _ _ _ T _ z ih =>
    rw [show extra k (z • T) = z • extra k T by
      ext i j; by_cases h : i.1.1 = j.1.1 <;> simp [extra,h]]
    exact ih.scale z
  | enlarge _ he ih => exact ih.enlarge he
  | pad _ ih => exact ih.pad

end QuantumSwitch.Accuracy.Optimal.Moments
