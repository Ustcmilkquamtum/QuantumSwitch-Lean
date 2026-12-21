import Accuracy.Optimal.Moments.Arrays

/-! # Contractions on the free scalar indices -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def wire (H : Type) [DecidableEq H] (X : Register) (B : CMatrix (Fin k)) :
    Op H (more k X) (more k X) := spect H (B ⊗ₖ (1 : CMatrix X))

def twoWires (H : Type) [DecidableEq H] (X : Register) (B D : CMatrix (Fin k)) :
    Op H (twice k X) (twice k X) := spect H (B ⊗ₖ (D ⊗ₖ (1 : CMatrix X)))

def swapIndex (X : Register) : twice k X ≃ twice k X :=
  ⟨fun i => (i.2.1,i.1,i.2.2),fun i => (i.2.1,i.1,i.2.2),fun _ => rfl,fun _ => rfl⟩

def switchIndex (H : Type) [DecidableEq H] (X : Register) :
    Op H (twice k X) (twice k X) :=
  spect H ((1 : CMatrix (twice k X)).submatrix (swapIndex X) id)

omit [Fintype H] in
theorem tile_wire (X : Register) (B : CMatrix (Fin k)) (i j : Fin k) :
    tile (wire H X B) i j = B i j • (1 : CMatrix (X × H)) := by
  ext ⟨x,u⟩ ⟨y,v⟩
  by_cases h : x = y <;> simp [tile,wire,spect,Matrix.one_apply,h,mul_ite]

omit [Fintype H] in
theorem tile_two (X : Register) (B D : CMatrix (Fin k)) (i j : Fin k) :
    tile (twoWires H X B D) i j = B i j • wire H X D := by
  ext
  simp [tile,wire,twoWires,spect,mul_assoc]

theorem tile_sandwich (B D : CMatrix (Fin k)) (T : Op H (more k X) (more k X)) (i j : Fin k) :
    tile (wire H X B * T * wire H X D) i j =
      ∑ r, ∑ s, (B i r * D s j) • tile T r s := by
  rw [tile_mul (Y := X)]
  simp_rw [tile_mul (Y := X),tile_wire,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
    Matrix.mul_one,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [mul_comm]

theorem two_apply (B D : CMatrix (Fin k)) (T : Op H (twice k X) Y) (i j : Fin k) :
    lane (lane (twoWires H X B D * T) i) j =
      ∑ r, ∑ s, (B i r * D j s) • lane (lane T r) s := by
  rw [lane_combine (Y := more k X),lane_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [tile_two,Matrix.smul_mul,lane_smul,lane_combine (Y := X),Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [tile_wire,Matrix.smul_mul,Matrix.one_mul,smul_smul]

theorem switch_apply (T : Op H (twice k X) Y) (i j : Fin k) :
    lane (lane (switchIndex H X * T) i) j = lane (lane T j) i := by
  ext ⟨x,u⟩ y
  simp [switchIndex,lane,spect,Matrix.mul_apply,Matrix.one_apply,swapIndex,Fintype.sum_prod_type,
    ite_mul]

end QuantumSwitch.Accuracy.Optimal.Moments
