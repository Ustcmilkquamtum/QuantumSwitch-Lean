import QuantumSwitch.Stinespring.Yoshida.Permutation
import LeanHaar.Haar
import LeanHaar.SchurWeyl

/-!
# Schur–Weyl duality in word coordinates

We transport the finite-dimensional Schur–Weyl and unitary-density theorems
of LeanHaar to rectangular tensor-product coordinates and arbitrary finite
local labels. This is the identification used in the permutation decoder.
-/

namespace QuantumSwitch.Yoshida

open QIT Matrix
open scoped TensorProduct

noncomputable section

variable {n d : ℕ}

private theorem schur_fin (X : CMatrix (Words n (Fin d)))
    (hX : ∀ W : Matrix.unitaryGroup (Fin d) ℂ,
      X * (parallelUnitary n W).val = (parallelUnitary n W).val * X) :
    X ∈ algebra (permutations (Fin d) n) := by
  let b := Basis.piTensorProduct (fun _ : Fin n => Pi.basisFun ℂ (Fin d))
  have diag (W : Matrix.unitaryGroup (Fin d) ℂ) :
      LinearMap.toMatrix b b (SchurWeyl.diagAction d n (Matrix.toLin' W.val)) =
        (parallelUnitary n W).val := by
    ext i j
    rw [SchurWeyl.toMatrix_diagAction]
    simp only [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    rfl
  have perm (g : Perm n) :
      LinearMap.toMatrix b b (SchurWeyl.permOp d g) = op (permutations (Fin d) n) g := by
    ext i j
    rw [SchurWeyl.toMatrix_permOp_apply, perm_entry]
  have h : Matrix.toLin b b X ∈ Submodule.span ℂ
      (Set.range (SchurWeyl.permOp (k := n) d)) := by
    refine SchurWeyl.schur_weyl.le (SchurWeyl.mem_centralizer_of_comm_unitary _ ?_)
    intro W
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b,
      LinearMap.toMatrix_toLin, diag]
    exact hX W
  have h' := Submodule.mem_map_of_mem (f := (LinearMap.toMatrix b b).toLinearMap) h
  rw [Submodule.map_span, ← Set.range_comp] at h'
  simpa only [LinearEquiv.coe_toLinearMap, LinearMap.toMatrix_toLin,
    Function.comp_def, perm, algebra] using h'

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

private def transport (e : E ≃ F) (n : ℕ) :
    CMatrix (Words n E) ≃ₐ[ℂ] CMatrix (Words n F) :=
  Matrix.reindexAlgEquiv ℂ ℂ ((Equiv.refl (Fin n)).arrowCongr e)

private theorem transport_perm (e : E ≃ F) (g : Perm n) :
    transport e n (op (permutations E n) g) = op (permutations F n) g := by
  ext i j
  change op (permutations E n) g (e.symm ∘ i) (e.symm ∘ j) = _
  rw [perm_entry, perm_entry]
  have he : ((e.symm ∘ i) = (e.symm ∘ j) ∘ g.symm) ↔ (i = j ∘ g.symm) := by
    constructor
    · intro h
      exact funext fun k => e.symm.injective (congrFun h k)
    · intro h
      rw [h]
      rfl
  simp only [he]

private def transportU (e : E ≃ F) (W : Matrix.unitaryGroup E ℂ) :
    Matrix.unitaryGroup F ℂ :=
  ⟨Matrix.reindexAlgEquiv ℂ ℂ e W.val, Matrix.mem_unitaryGroup_iff'.mpr (by
    let f := Matrix.reindexAlgEquiv ℂ ℂ e
    change f W.valᴴ * f W.val = 1
    have h : W.valᴴ * W.val = 1 := Matrix.mem_unitaryGroup_iff'.mp W.property
    rw [← map_mul, h, map_one])⟩

private theorem transport_parallel (e : E ≃ F) (W : Matrix.unitaryGroup E ℂ) (n : ℕ) :
    transport e n (parallelUnitary n W).val = (parallelUnitary n (transportU e W)).val := rfl

/-- The commutant of all simultaneous unitary rotations is spanned by
copy permutations. This includes n larger than the local dimension. -/
theorem schur (X : CMatrix (Words n E))
    (hX : ∀ W : Matrix.unitaryGroup E ℂ,
      X * (parallelUnitary n W).val = (parallelUnitary n W).val * X) :
    X ∈ algebra (permutations E n) := by
  let e := Fintype.equivFin E
  let f := transport e n
  have h : f X ∈ algebra (permutations (Fin (Fintype.card E)) n) := by
    apply schur_fin
    intro W
    apply f.symm.injective
    rw [map_mul, map_mul, f.symm_apply_apply]
    change X * transport e.symm n (parallelUnitary n W).val =
      transport e.symm n (parallelUnitary n W).val * X
    rw [transport_parallel]
    exact hX _
  rw [algebra] at h
  have h' := Submodule.mem_map_of_mem (f := f.symm.toLinearEquiv.toLinearMap) h
  rw [Submodule.map_span, ← Set.range_comp] at h'
  have he : f.symm.toLinearEquiv.toLinearMap ∘ op (permutations (Fin (Fintype.card E)) n) =
      op (permutations E n) := by
    funext g
    exact transport_perm e.symm g
  rw [he] at h'
  change f.symm (f X) ∈ algebra (permutations E n) at h'
  rwa [f.symm_apply_apply] at h'

end

end QuantumSwitch.Yoshida
