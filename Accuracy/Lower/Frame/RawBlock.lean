import Accuracy.Lower.Frame.Filter
import Accuracy.Lower.Frame.Fresh

/-!
# Block indices and tests for the last insertion

The ordered sum retains x and y as external registers until the second
transfer. Its raw last map matches the y register against the private X
coordinate and passes x to the output. The two comparison tests concern
respectively (R,Y) and (y,X).
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Lower.Frame

open Matrix QIT
open scoped ComplexConjugate Kronecker

abbrev Block (k : ℕ) (R : Type) := Pair k × R

variable {k : ℕ} {R S : Type} [Fintype R] [Fintype S]
  {a : ℝ}

def side (B : Matrix (S × Fin k) (R × Fin k) ℂ) :
    Matrix ((S × Fin k) × Fin k) R ℂ :=
  Matrix.of fun z r => B z.1 (r,z.2)

def byBlock (B : Matrix (S × Fin k) (R × Fin k) ℂ) :
    Matrix ((Block k S × Fin k) × Fin k) (Block k R) ℂ :=
  Matrix.of fun z p => if z.1.1.1 = p.1 then B (z.1.1.2,z.1.2) (p.2,z.2) else 0

def bellTest (k : ℕ) (R : Type) [DecidableEq R] :
    Matrix ((Fin k × R) × Fin k) (Block k R) ℂ :=
  Matrix.of fun z p =>
    if z.1.1 = p.1.1 ∧ z.1.2 = p.2 ∧ z.2 = p.1.2 then bell k else 0

def closeRaw (B : Matrix (S × Fin k) (R × Fin k) ℂ) :
    Matrix (S × Pair k) (Block k R × Pair k) ℂ :=
  Matrix.of fun p q => if p.2.1 = q.1.1.1 ∧ q.1.1.2 = q.2.1 then
    (k : ℂ)⁻¹ * B (p.1,p.2.2) (q.1.2,q.2.2) else 0

theorem side_leg (P : CMatrix (Pair k)) : side (endpoint P) = leg P := rfl

theorem byBlock_bound {B : Matrix (S × Fin k) (R × Fin k) ℂ}
    (h : Bound a (side B)) : Bound a (byBlock B) := by
  let f : ((Block k S × Fin k) × Fin k) ≃ Pair k × ((S × Fin k) × Fin k) :=
    { toFun := fun z => (z.1.1.1,(z.1.1.2,z.1.2),z.2)
      invFun := fun z => (((z.1,z.2.1.1),z.2.1.2),z.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : byBlock B = Matrix.of (fun i j =>
      ((1 : CMatrix (Pair k)) ⊗ₖ side B) (f i) ((Equiv.refl _) j)) := by
    ext i j
    simp [byBlock, Matrix.one_apply, side, f, ite_mul]
  rw [he]
  exact h.tensor_left.permute (Equiv.refl _) f

theorem bell_test_bound (k : ℕ) (R : Type) [Fintype R] [DecidableEq R] :
    Bound (k : ℝ)⁻¹ (bellTest k R) := by
  let f : ((Fin k × R) × Fin k) ≃ Block k R :=
    { toFun := fun z => ((z.1.1,z.2),z.1.2)
      invFun := fun z => ((z.1.1,z.2),z.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  intro v
  have he : bellTest k R *ᵥ v = bell k • (fun i => v (f i)) := by
    funext i
    simp [bellTest, Matrix.mulVec, dotProduct, ite_and, Fintype.sum_prod_type, ite_mul, f]
  rw [he, weight_scale, weight_reindex f, bell_norm_sq]

/-- The y,X contraction is left unnormalized in this intermediate vector. -/
def tied (v : Block k R × Pair k → ℂ) (x : Fin k) (p : R × Fin k) : ℂ :=
  ∑ y, v (((x,y),p.1),y,p.2)

omit [Fintype S] in
theorem close_apply (B : Matrix (S × Fin k) (R × Fin k) ℂ)
    (v : Block k R × Pair k → ℂ) (s : S) (x i : Fin k) :
    (closeRaw B *ᵥ v) (s,x,i) = (k : ℂ)⁻¹ * (B *ᵥ tied v x) (s,i) := by
  simp [closeRaw, tied, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_and,
    ite_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]

omit [Fintype S] in
theorem byBlock_apply (B : Matrix (S × Fin k) (R × Fin k) ℂ)
    (v : Block k R × Pair k → ℂ) (p : Pair k) (s : S) (i j : Fin k) :
    (core false (byBlock B) *ᵥ v) (((p,s),i),j) =
      (B *ᵥ fun u => v ((p,u.1),j,u.2)) (s,i) := by
  simp [byBlock, core, axis, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

theorem bell_test_apply [DecidableEq R] (v : Block k R × Pair k → ℂ)
    (x : Fin k) (r : R) (j : Fin k) :
    (core true (bellTest k R) *ᵥ v) ((x,r),j) = bell k * tied v x (r,j) := by
  simp [bellTest, core, axis, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_and,
    ite_mul, tied, Finset.mul_sum]

end QuantumSwitch.Accuracy.Lower.Frame
