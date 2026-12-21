import Accuracy.Optimal.Moments.WireCost

/-! # Permutations of spectator factors and extension by an idle index -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments

open QIT Matrix Shared Lower Lower.Frame Gaussian
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

variable {H : Type} [Fintype H] [DecidableEq H] {X Y Z U : Register} {k n m p d : ℕ}
  {ℓ a b c t : ℝ}

def extra (k : ℕ) (T : Op H Y X) : Op H (more k Y) (more k X) :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then T (i.1.2,i.2) (j.1.2,j.2) else 0

omit [Fintype H] [DecidableEq H] in
theorem tile_extra (T : Op H Y X) (i j : Fin k) :
    tile (extra k T) i j = if i = j then T else 0 := by
  split <;> rename_i h <;> ext <;> simp [extra,tile,h]

omit [Fintype H] in
theorem extra_one (k : ℕ) (X : Register) :
    extra k (X := X) (Y := X) (1 : CMatrix (X × H)) = 1 := by
  ext ⟨⟨i,x⟩,u⟩ ⟨⟨j,y⟩,v⟩
  by_cases h : i = j <;> simp [Matrix.one_apply,h,extra]

omit [DecidableEq H] in
theorem extra_mul (k : ℕ) (T : Op H Z Y) (R : Op H Y X) :
    extra k (T*R) = extra k T * extra k R := by
  refine tile_ext fun i j => ?_
  rw [tile_mul (Y := Y)]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [tile_extra,h]
  · intro b _ h; simp [tile_extra,Ne.symm h]
  · simp

omit [Fintype H] [DecidableEq H] in
theorem extra_adj (k : ℕ) (T : Op H Y X) : extra k Tᴴ = (extra k T)ᴴ := by
  ext i j
  by_cases h : i.1.1 = j.1.1 <;> simp [extra,h,eq_comm]

omit [Fintype H] [DecidableEq H] in
theorem extra_tensor (k : ℕ) (A : Matrix Y X ℂ) (B : CMatrix H) :
    extra k (X := X) (Y := Y) (A ⊗ₖ B) = ((1 : CMatrix (Fin k)) ⊗ₖ A) ⊗ₖ B := by
  ext
  simp [extra,Matrix.one_apply,ite_mul]

def reindexOp (e : Z ≃ Y) (g : U ≃ X) (T : Op H Y X) : Op H Z U :=
  Matrix.of fun i j => T (e i.1,i.2) (g j.1,j.2)

def carry (H : Type) [DecidableEq H] (e : Z ≃ Y) : Op H Z Y :=
  spect H ((1 : CMatrix Y).submatrix e id)

theorem carry_left (e : Z ≃ Y) (T : Op H Y X) (i : Z × H) (j : X × H) :
    (carry H e * T) i j = T (e i.1,i.2) j := by
  simp [carry,spect,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

theorem carry_right (g : U ≃ X) (T : Op H Y X) (i : Y × H) (j : U × H) :
    (T * (carry H g)ᴴ) i j = T i (g j.1,j.2) := by
  have ht : (carry H g * Tᴴ)ᴴ i j = star (Tᴴ (g j.1,j.2) i) :=
    congrArg star (carry_left g Tᴴ j i)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at ht
  simpa using ht

theorem Product.reindex {A : Alphabet H} {T : Op H Y X} (h : Product A p a T)
    (e : Z ≃ Y) (g : U ≃ X) : Product A p a (reindexOp e g T) := by
  have hh {V W : Register} (u : V ≃ W) : Product A 0 1 (carry H u) := by
    have hi : Bound ((1:ℝ)^2) (1 : CMatrix W) := by intro v; simp
    exact single _ zero_le_one (hi.permute (Equiv.refl _) u)
  have he : reindexOp e g T = carry H e * T * (carry H g)ᴴ := by
    ext i j
    rw [carry_right,carry_left]; rfl
  rw [he]
  simpa using ((hh e).mul h).mul (hh g).adj

end QuantumSwitch.Accuracy.Optimal.Moments
