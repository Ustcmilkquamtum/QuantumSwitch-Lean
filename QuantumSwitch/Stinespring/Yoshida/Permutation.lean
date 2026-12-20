import QuantumSwitch.Stinespring.Yoshida.Frame
import QuantumSwitch.Channels.Words

/-!
# The representation of permutations of the parallel wires

A permutation g acts on coordinate labels by x ↦ x ∘ g⁻¹. The same operation
can be applied to any system, its environment, or their joint output.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix Wires

noncomputable section

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ} {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- The basis permutation of the n copies. -/
def permute (E : Type) (g : Perm n) : Words n E ≃ Words n E :=
  g.arrowCongr (Equiv.refl E)

omit [Fintype E] [DecidableEq E] in
theorem permute_apply (g : Perm n) (x : Words n E) : permute E g x = x ∘ g.symm := rfl

omit [Fintype E] [DecidableEq E] in
theorem permute_symm (g : Perm n) (x : Words n E) : (permute E g).symm x = x ∘ g := rfl

def permutations (E : Type) [Fintype E] [DecidableEq E] (n : ℕ) :
    Rep (Perm n) (Words n E) where
  toFun g := ⟨(ReferenceIsometry.ofEquiv (permute E g)).matrix,
    Matrix.mem_unitaryGroup_iff'.mpr (ReferenceIsometry.ofEquiv (permute E g)).isometry⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    change (ReferenceIsometry.ofEquiv (permute E (1 : Perm n))).matrix i j =
      (1 : CMatrix (Words n E)) i j
    rw [ReferenceIsometry.ofEquiv_matrix_apply, Matrix.one_apply]
    rfl
  map_mul' g h := by
    apply Subtype.ext
    ext i j
    change (ReferenceIsometry.ofEquiv (permute E (g*h))).matrix i j =
      ((ReferenceIsometry.ofEquiv (permute E g)).matrix *
        (ReferenceIsometry.ofEquiv (permute E h)).matrix) i j
    rw [rewire_mul_apply, ReferenceIsometry.ofEquiv_matrix_apply,
      ReferenceIsometry.ofEquiv_matrix_apply]
    simp only [Equiv.symm_apply_eq]
    rfl

theorem perm_entry (g : Perm n) (x y : Words n E) :
    op (permutations E n) g x y = if x = y ∘ g.symm then 1 else 0 := rfl

theorem perm_conj (g : Perm n) (X : CMatrix (Words n E)) :
    op (permutations E n) g * X * (op (permutations E n) g)ᴴ =
      X.submatrix (permute E g).symm (permute E g).symm := by
  rw [← reindex_map]
  exact (MatrixMap.ofReferenceIsometry_apply (ReferenceIsometry.ofEquiv (permute E g)) X).symm

/-- Permutations of copies commute with the simultaneous action of a
single operator on every copy, without a unitarity restriction. -/
theorem perm_tensor_commute (g : Perm n) (X : CMatrix E) :
    op (permutations E n) g * Words.tensor (fun _ : Fin n => X) =
      Words.tensor (fun _ : Fin n => X) * op (permutations E n) g := by
  let Y := Words.tensor (fun _ : Fin n => X)
  have h : op (permutations E n) g * Y * (op (permutations E n) g)ᴴ = Y := by
    rw [perm_conj]
    ext i j
    change (∏ k, X (i (g k)) (j (g k))) = ∏ k, X (i k) (j k)
    exact Fintype.prod_equiv g _ _ (fun _ => rfl)
  have h' := congrArg (fun Z => Z * op (permutations E n) g) h
  simpa only [Matrix.mul_assoc, op_adjoint_mul, Matrix.mul_one] using h'

/-- A unitary on an environment acts simultaneously on all n copies. -/
def parallelUnitary (n : ℕ) (U : Matrix.unitaryGroup E ℂ) :
    Matrix.unitaryGroup (Words n E) ℂ :=
  ⟨Words.tensor (fun _ : Fin n => U.val), Matrix.mem_unitaryGroup_iff'.mpr (by
    change (Words.tensor (fun _ : Fin n => U.val))ᴴ * Words.tensor (fun _ : Fin n => U.val) = 1
    rw [Words.tensor_adjoint, Words.tensor_mul]
    have hu : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    simp_rw [hu]
    exact Words.tensor_one n E)⟩

theorem parallelUnitary_mul (n : ℕ) (U W : Matrix.unitaryGroup E ℂ) :
    (parallelUnitary n (U * W)).val = (parallelUnitary n U).val * (parallelUnitary n W).val :=
  (Words.tensor_mul (fun _ : Fin n => U.val) (fun _ : Fin n => W.val)).symm

theorem perm_parallel_commute (g : Perm n) (U : Matrix.unitaryGroup E ℂ) :
    op (permutations E n) g * (parallelUnitary n U).val =
      (parallelUnitary n U).val * op (permutations E n) g :=
  perm_tensor_commute g _

end

end QuantumSwitch.Yoshida
