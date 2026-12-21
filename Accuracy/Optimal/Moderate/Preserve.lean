import Accuracy.Optimal.Shared.RowLower
import Accuracy.Optimal.Shared.Split

/-!
# Preservation of a row cut under extracting or changing tensor factors

The transposed map carries a symmetric sublist to a symmetric sublist.
The argument works for rectangular maps and permits a bounded number of
exceptional output positions.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moderate

open QIT Matrix Young Shared Equiv
open scoped ComplexConjugate

variable {n m h g : ℕ} {T D : Type}
    [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]

theorem rows_map (M : Matrix (Words m D) (Words n T) ℂ)
    (H : ∀ s : Finset (Fin m), s.card = g + 1 →
      ∃ t : Finset (Fin n), t.card = h + 1 ∧
        ∀ w, SymmetricOn (wires D m) 1 s w → SymmetricOn (wires T n) 1 t (Mᴴ *ᵥ w))
    {v : Words n T → ℂ} (hv : rowCut T n h *ᵥ v = v) :
    rowCut D m g *ᵥ (M *ᵥ v) = M *ᵥ v := by
  apply rowCut_fixed_iff_sym_zero.mpr
  intro s hs
  obtain ⟨t,ht,hM⟩ := H s hs
  have hz : rowCut T n h * (Mᴴ * subsetSym (wires D m) s) = 0 := by
    apply mulVec_injective
    funext w
    rw [Matrix.zero_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact rowCut_kill_symmetric ht (hM _ (subsetSym_symmetric _ _ _))
  have he := congrArg Matrix.conjTranspose hz
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    subsetSym_adjoint (wires_unitary D m),rowCut_adjoint,Matrix.conjTranspose_zero] at he
  rw [← hv,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he,Matrix.zero_mulVec]

theorem rows_embedding (M : Matrix (Words m D) (Words n T) ℂ)
    (f : Fin m ↪ Fin n)
    (H : ∀ i j, S (wires D m) i j * M = M * S (wires T n) (f i) (f j))
    {v : Words n T → ℂ} (hv : rowCut T n h *ᵥ v = v) :
    rowCut D m h *ᵥ (M *ᵥ v) = M *ᵥ v := by
  refine rows_map M (fun s hs => ⟨s.image f,(Finset.card_image_of_injective _ f.injective).trans hs,
    ?_⟩) hv
  intro w hw a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  have he := congrArg Matrix.conjTranspose (H i j)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,S,S,
    wires_unitary D m,wires_unitary T n] at he
  simp at he
  rw [Matrix.mulVec_mulVec,S,← he,← Matrix.mulVec_mulVec]
  have ht := hw i hi j hj (fun hij => hab (congrArg f hij))
  rw [S,one_smul] at ht
  rw [ht,one_smul]

end QuantumSwitch.Accuracy.Optimal.Moderate
