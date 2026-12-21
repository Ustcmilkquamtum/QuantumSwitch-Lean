import Accuracy.Optimal.Moments.Alphabet
import Accuracy.Optimal.Moments.Grid

/-! # Rows and square blocks on one additional index -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

abbrev more (k : ℕ) (X : Register) := Register.of (Fin k × X)
abbrev twice (k : ℕ) (X : Register) := more k (more k X)

def lane (T : Op H (more k Y) X) (i : Fin k) : Op H Y X :=
  T.submatrix (fun p => ((i,p.1),p.2)) id

def tile (T : Op H (more k Y) (more k X)) (i j : Fin k) : Op H Y X :=
  T.submatrix (fun p => ((i,p.1),p.2)) (fun p => ((j,p.1),p.2))

omit [Fintype H] [DecidableEq H] in
theorem lane_ext {T R : Op H (more k Y) X} (h : ∀ i, lane T i = lane R i) : T = R := by
  ext ⟨⟨i,y⟩,u⟩ z
  exact congrArg (fun M => M (y,u) z) (h i)

omit [Fintype H] [DecidableEq H] in
theorem tile_ext {T R : Op H (more k Y) (more k X)}
    (h : ∀ i j, tile T i j = tile R i j) : T = R := by
  ext ⟨⟨i,y⟩,u⟩ ⟨⟨j,x⟩,v⟩
  exact congrArg (fun M => M (y,u) (x,v)) (h i j)

omit [DecidableEq H] in
theorem lane_mul (T : Op H (more k Z) Y) (R : Op H Y X) (i : Fin k) :
    lane (T*R) i = lane T i * R := rfl

omit [DecidableEq H] in
theorem tile_mul (T : Op H (more k Z) (more k Y)) (R : Op H (more k Y) (more k X))
    (i j : Fin k) :
    tile (T*R) i j = ∑ r : Fin k, tile T i r * tile R r j := by
  ext
  simp only [tile,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

omit [DecidableEq H] in
theorem lane_combine (T : Op H (more k Z) (more k Y)) (R : Op H (more k Y) X)
    (i : Fin k) :
    lane (T*R) i = ∑ r : Fin k, tile T i r * lane R r := by
  ext
  simp only [lane,tile,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.sum_apply,
    Fintype.sum_prod_type,id_eq]

omit [Fintype H] [DecidableEq H] in
theorem tile_lift (G : CMatrix H) (i j : Fin k) :
    tile (liftOp (more k X) G) i j = if i = j then liftOp X G else 0 := by
  ext
  by_cases h : i = j <;> simp [tile,liftOp,h,Matrix.one_apply]

omit [DecidableEq H] in
theorem tile_left (G : CMatrix H) (T : Op H (more k Y) (more k X)) (i j : Fin k) :
    tile (liftOp (more k Y) G * T) i j = liftOp Y G * tile T i j := by
  rw [tile_mul (Y := Y)]
  simp_rw [tile_lift]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

omit [DecidableEq H] in
theorem tile_right (G : CMatrix H) (T : Op H (more k Y) (more k X)) (i j : Fin k) :
    tile (T * liftOp (more k X) G) i j = tile T i j * liftOp X G := by
  rw [tile_mul (Y := X)]
  simp_rw [tile_lift]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

omit [DecidableEq H] in
theorem lane_left (G : CMatrix H) (T : Op H (more k Y) X) (i : Fin k) :
    lane (liftOp (more k Y) G * T) i = liftOp Y G * lane T i := by
  rw [lane_combine (Y := Y)]
  simp_rw [tile_lift]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

omit [Fintype H] [DecidableEq H] in
theorem lane_sum {I : Type} (s : Finset I) (f : I → Op H (more k Y) X) (i : Fin k) :
    lane (∑ r ∈ s, f r) i = ∑ r ∈ s, lane (f r) i := by
  ext
  simp [lane,Matrix.sum_apply]

omit [Fintype H] [DecidableEq H] in
theorem tile_sum {I : Type} (s : Finset I) (f : I → Op H (more k Y) (more k X)) (i j : Fin k) :
    tile (∑ r ∈ s, f r) i j = ∑ r ∈ s, tile (f r) i j := by
  ext
  simp [tile,Matrix.sum_apply]

omit [Fintype H] [DecidableEq H] in
theorem lane_smul (z : ℂ) (T : Op H (more k Y) X) (i : Fin k) :
    lane (z • T) i = z • lane T i := rfl

omit [Fintype H] [DecidableEq H] in
theorem tile_smul (z : ℂ) (T : Op H (more k Y) (more k X)) (i j : Fin k) :
    tile (z • T) i j = z • tile T i j := rfl

end QuantumSwitch.Accuracy.Optimal.Moments
