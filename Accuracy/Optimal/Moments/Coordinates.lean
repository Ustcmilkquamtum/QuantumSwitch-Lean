import Accuracy.Optimal.Moments.Samples

/-!
# Commuting the spectator and frame actions in the isometric coordinates

Both sides act by the indicated matrices, without an inverse on the
image of the coefficient Gram operator.
-/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Moments.Layers
open QIT Matrix Lower Lower.Frame MeasureTheory
open scoped Kronecker

variable {L : Layers} {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
  (a : L.Rows T) {X Y : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem pack_matrix (M : Matrix (L.Space T) X ℂ) (A : CMatrix (L.Space T))
    (B : Matrix Y X ℂ) (h : Commute (embed a) A) :
    pack a (A * M * Bᵀ) = (A ⊗ₖ B) *ᵥ pack a M := by
  funext ⟨u,y⟩
  change (embed a * (A*M*Bᵀ)) u y = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.eq,Matrix.mul_assoc A (embed a),
      Matrix.mulVec,dotProduct,Fintype.sum_prod_type, Matrix.mul_assoc]
  simp only [pack, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq X] in
theorem pack_output (M : Matrix (L.Space T) X ℂ) (B : Matrix Y X ℂ) :
    pack a (M * Bᵀ) = ((1 : CMatrix (L.Space T)) ⊗ₖ B) *ᵥ pack a M := by
  simpa only [Matrix.one_mul] using pack_matrix a M 1 B (Commute.one_right _)

theorem pack_left (M : Matrix (L.Space T) X ℂ) (A : CMatrix (L.Space T))
    (h : Commute (embed a) A) :
    pack a (A * M) = (A ⊗ₖ (1 : CMatrix X)) *ᵥ pack a M := by
  simpa only [Matrix.transpose_one,Matrix.mul_one] using pack_matrix a M A (1 : CMatrix X) h

theorem pack_deriv (M : Matrix (L.Space T) X ℂ) (i j : T) :
    weight ((L.gen (Matrix.single i j 1) ⊗ₖ (1 : CMatrix X)) *ᵥ pack a M) =
      ∫ V, weight (fun x => Haar.D i j (fun W => onFrame a M W x) V) ∂unitaryHaarMeasure := by
  simp_rw [onFrame_deriv]
  rw [← pack_left _ _ _ (embed_gen a _),pack_weight]

theorem pack_change (M : Matrix (L.Space T) X ℂ) (A : CMatrix T) :
    weight ((L.action A ⊗ₖ (1 : CMatrix X)) *ᵥ pack a M) =
      ∫ V : Haar.Frame T, weight (sample a M (V.val*A)) ∂unitaryHaarMeasure := by
  simp_rw [sample_mul]
  rw [← pack_left _ _ _ (embed_action a _),pack_weight]
  rfl

omit [DecidableEq X] in
theorem pack_spectator [Fintype Y] (M : Matrix (L.Space T) X ℂ) (B : Matrix Y X ℂ) :
    weight (((1 : CMatrix (L.Space T)) ⊗ₖ B) *ᵥ pack a M) =
      ∫ V, weight (B *ᵥ onFrame a M V) ∂unitaryHaarMeasure := by
  rw [← pack_output,pack_weight]
  simp only [onFrame,sample_output]

end QuantumSwitch.Accuracy.Optimal.Moments.Layers
