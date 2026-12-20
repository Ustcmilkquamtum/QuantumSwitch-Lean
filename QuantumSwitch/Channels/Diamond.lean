import QuantumSwitch.Channels.Hybrid
import QIT.States.Purification.GramFactorization
import QIT.States.Purification.Canonical

/-!
# Why an arbitrary finite reference gives the same diamond distance

For any bipartite state, purify its left marginal on a reference of the
same dimension as the input. The original state is recovered by a channel
on that reference. This follows by comparing two rectangular factors of the
same positive matrix, and does not assume that the marginal has full rank.
-/

namespace QuantumSwitch

open QIT Matrix

noncomputable section

variable {A B R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R]

/-- Trace distance of states is at most one. -/
theorem state_distance_le_one (ρ σ : State A) : ρ.normalizedTraceDistance σ ≤ 1 := by
  have h := traceNorm_add_le ρ.matrix (-σ.matrix)
  rw [← sub_eq_add_neg, traceNorm_neg,
    traceNorm_posSemidef_eq_trace_re _ ρ.pos, traceNorm_posSemidef_eq_trace_re _ σ.pos,
    ρ.trace_eq_one, σ.trace_eq_one, Complex.one_re] at h
  change (1 / 2 : ℝ) * traceNorm (ρ.matrix - σ.matrix) ≤ 1
  linarith

namespace Wires

/-- A factorization of the input marginal with one column index for the
actual reference and one more for a purification of the entire state. -/
private def enlargedFactor (ρ : State (A × R)) : Matrix A (R × (A × R)) ℂ :=
  Matrix.of fun x r => ρ.sqrtMatrix (x,r.1) r.2

private theorem sqrtGram (ρ : State A) : ρ.sqrtMatrix * ρ.sqrtMatrixᴴ = ρ.matrix := by
  rw [ρ.sqrtMatrix_isHermitian.eq, ρ.sqrtMatrix_mul_self]

private theorem enlargedFactor_gram (ρ : State (A × R)) :
    ρ.marginalA.sqrtMatrix * ρ.marginalA.sqrtMatrixᴴ =
      enlargedFactor ρ * (enlargedFactor ρ)ᴴ := by
  rw [sqrtGram]
  ext x y
  change partialTraceB ρ.matrix x y = _
  rw [← sqrtGram ρ]
  simp only [partialTraceB, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, enlargedFactor, Matrix.of_apply]

/-- The common purification on an input-sized reference. -/
def smallPurification (ρ : State (A × R)) : State (A × A) :=
  ρ.marginalA.canonicalPurification.state.reindex (Equiv.prodComm A A)

theorem smallPurification_entry (ρ : State (A × R)) (x y i j : A) :
    (smallPurification ρ).matrix (x,i) (y,j) =
      ρ.marginalA.sqrtMatrix x i * star (ρ.marginalA.sqrtMatrix y j) := rfl

private theorem recover_from_factor (ρ : State (A × R))
    (V : ReferenceIsometry A (R × (A × R)))
    (hV : enlargedFactor ρ = ρ.marginalA.sqrtMatrix * V.matrixᵀ) :
    ((Channel.idChannel A).prod V.outputChannel).applyState (smallPurification ρ) = ρ := by
  apply State.ext
  ext ⟨x,r⟩ ⟨y,s⟩
  change MatrixMap.kron (Channel.idChannel A).map V.outputChannel.map
    (smallPurification ρ).matrix (x,r) (y,s) = ρ.matrix (x,r) (y,s)
  rw [MatrixMap.kron_idChannel_left_apply_slice]
  let P := ρ.marginalA.sqrtMatrix
  change V.outputChannel.map (Matrix.vecMulVec (P x) (fun j => star (P y j))) r s = _
  rw [ReferenceIsometry.outputChannel_map, ← sqrtGram ρ]
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  unfold partialTraceB
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]
  have h₁ : V.matrix.mulVec (P x) (r,k) = ρ.sqrtMatrix (x,r) k := by
    change _ = enlargedFactor ρ x (r,k)
    rw [hV]
    simp [P, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  have h₂ : Matrix.vecMul (fun j => star (P y j)) V.matrixᴴ (s,k) =
      star (ρ.sqrtMatrix (y,s) k) := by
    change _ = star (enlargedFactor ρ y (s,k))
    rw [hV]
    simp [P, Matrix.vecMul, dotProduct, Matrix.mul_apply]
  rw [h₁, h₂]

/-- Every finite reference state is a postprocessing of an input-sized
purification, using a channel that leaves the input untouched. -/
theorem recover_reference (ρ : State (A × R)) :
    ∃ N : Channel A R, ((Channel.idChannel A).prod N).applyState (smallPurification ρ) = ρ := by
  obtain ⟨⟨_,r⟩⟩ := ρ.nonempty
  have hc : Fintype.card A ≤ Fintype.card (R × (A × R)) :=
    Fintype.card_le_of_injective (fun x : A => (r,x,r))
      (fun x y h => congrArg (fun p => p.2.1) h)
  obtain ⟨V,hV⟩ := ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
    _ _ (enlargedFactor_gram ρ) hc
  exact ⟨V.outputChannel, recover_from_factor ρ V hV⟩

end Wires

namespace CompleteBound

variable [Nonempty A] {Φ Ψ : Channel A B} {ε : ℝ}

/-- The input-sized reference bound follows directly from the actual supremum. -/
theorem of_diamond_input (h : Channel.diamondTraceDistance Φ Ψ ≤ ε) :
    Channel.AncillaTraceDistanceBound (r := A) Φ Ψ ε := by
  intro ρ
  refine le_trans ?_ h
  unfold Channel.diamondTraceDistance
  refine le_csSup ?_ ⟨ρ,rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨σ,rfl⟩
  exact state_distance_le_one _ _

omit [Nonempty A] in
/-- The converse to restricting the reference to the input dimension. -/
theorem of_input (h : Channel.AncillaTraceDistanceBound (r := A) Φ Ψ ε) :
    CompleteBound Φ Ψ ε := by
  intro R _ _ ρ
  obtain ⟨N,hN⟩ := Wires.recover_reference ρ
  rw [← hN, Wires.prod_id_commute, Wires.prod_id_commute]
  exact (Channel.normalizedTraceDistance_applyState_le _ _ _).trans (h _)

theorem iff_diamond :
    CompleteBound Φ Ψ ε ↔ Channel.diamondTraceDistance Φ Ψ ≤ ε :=
  ⟨fun h => Channel.diamondTraceDistance_le_of_ancillaBound (h A),
    fun h => of_input (of_diamond_input h)⟩

end CompleteBound

end

end QuantumSwitch
