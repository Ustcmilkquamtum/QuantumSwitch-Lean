import QuantumSwitch.Circuits.Programmed.Mixed
import QuantumSwitch.Channels.Switch

/-!
# The Choi rank of a channel with an auxiliary unitary factor

All vectorizations use the input-first convention. Regrouping the four
Choi indices exhibits a tensor product with one unnormalized pure matrix.
The lower rank bound is witnessed by any nonzero entry of the unitary.
-/

namespace QuantumSwitch.Learning

open QIT Matrix
open scoped Kronecker

noncomputable section

variable {T H : Type} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
theorem tensor_rank_one (X : CMatrix T) {v : H → ℂ} (hv : ∃ i, v i ≠ 0) :
    (X ⊗ₖ rankOneMatrix v).rank = X.rank := by
  let R := ProgrammedSwitch.insert T v
  have he : X ⊗ₖ rankOneMatrix v = R * X * Rᴴ := by
    ext ⟨i,a⟩ ⟨j,b⟩
    exact (ProgrammedSwitch.mul_insert v X i j a b).symm
  apply Nat.le_antisymm
  · rw [he]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  obtain ⟨a,ha⟩ := hv
  let c := v a * star (v a)
  have hc : c ≠ 0 := mul_ne_zero ha (star_ne_zero.mpr ha)
  have hs : (X ⊗ₖ rankOneMatrix v).submatrix (fun i => (i,a)) (fun i => (i,a)) = c • X := by
    ext i j
    exact mul_comm _ _
  have hl := Matrix.rank_submatrix_le (X ⊗ₖ rankOneMatrix v) (fun i => (i,a)) (fun i => (i,a))
  rw [hs] at hl
  apply le_trans _ hl
  have hr := Matrix.rank_mul_le_right (c⁻¹ • (1 : CMatrix T)) (c • X)
  simpa only [Matrix.smul_mul, Matrix.one_mul, inv_smul_smul₀ hc] using hr

def unitary (U : ReferenceIsometry H H) : Channel H H := Channel.ofReferenceIsometry U

theorem unitary_choi (U : ReferenceIsometry H H) :
    MatrixMap.choi (unitary U).map = rankOneMatrix (inputFirstVec U.matrix) := by
  change MatrixMap.choi (MatrixMap.ofKraus (fun _ : Unit => U.matrix)) = _
  rw [MatrixMap.choi_ofKraus, Fintype.sum_unique]
  rfl

theorem unitary_nonzero [Nonempty H] (U : ReferenceIsometry H H) :
    ∃ i, inputFirstVec U.matrix i ≠ 0 := by
  by_contra! he
  have hz : U.matrix = 0 := by
    ext i j
    exact he (j,i)
  have hu := U.isometry
  rw [hz, Matrix.mul_zero] at hu
  exact zero_ne_one hu

theorem product_choi (N : Channel T T) (U : ReferenceIsometry H H) :
    MatrixMap.choi (N.prod (unitary U)).map =
      (MatrixMap.choi N.map ⊗ₖ rankOneMatrix (inputFirstVec U.matrix)).submatrix
        (Equiv.prodProdProdComm T H T H) (Equiv.prodProdProdComm T H T H) := by
  rw [← unitary_choi]
  exact MatrixMap.choi_kron N.map (unitary U).map

theorem product_rank [Nonempty H] (N : Channel T T) (U : ReferenceIsometry H H) :
    (MatrixMap.choi (N.prod (unitary U)).map).rank = (MatrixMap.choi N.map).rank := by
  rw [product_choi, Matrix.rank_submatrix, tensor_rank_one _ (unitary_nonzero U)]

theorem rank_le (N : Channel T T) :
    (MatrixMap.choi N.map).rank ≤ Fintype.card T ^ 2 := by
  simpa only [Fintype.card_prod, sq] using (MatrixMap.choi N.map).rank_le_card_width

theorem identity_factor (H : Type) [Fintype H] [DecidableEq H] :
    unitary (ReferenceIsometry.ofEquiv (Equiv.refl H)) = Channel.idChannel H := by
  apply Wires.channel_eq_of_map_eq
  apply LinearMap.ext
  intro X
  rw [Wires.idChannel_map]
  change (Channel.reindex (Equiv.refl H)).map X = X
  rw [Wires.reindex_map]
  rfl

theorem identity_rank (N : Channel T T) (H : Type) [Fintype H]
    [DecidableEq H] [Nonempty H] :
    (MatrixMap.choi (N.prod (Channel.idChannel H)).map).rank = (MatrixMap.choi N.map).rank := by
  rw [← identity_factor, product_rank]

end

end QuantumSwitch.Learning
