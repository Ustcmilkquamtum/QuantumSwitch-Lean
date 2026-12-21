import Accuracy.Optimal.Shared.Calibration.Test

/-! # Padding thin factors and adjoining the untested tensor leg -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame Gaussian Precision

variable {k m : ℕ}

theorem thin {P : CMatrix (Fin k)} (hp : IsStarProjection P) (hr : P.rank ≤ m) :
    ∃ J : Matrix (Fin k) (Fin m) ℂ, J*Jᴴ = P ∧ ‖J‖ ≤ 1 := by
  let V := Carrier.ofProjection hp
  have h : Fintype.card V.space ≤ m := (rank_of_isometry V.iso V.image).symm.trans_le hr
  let e : V.space ↪ Fin m := (Fintype.equivFin V.space).toEmbedding.trans (Fin.castLEEmb h)
  let W := Matrix.of (fun (i : V.space) (j : Fin m) => if e i = j then (1:ℂ) else 0)
  have hw : W * Wᴴ = (1 : CMatrix V.space) := by
    ext i j
    simp [W,Matrix.mul_apply,Matrix.one_apply,eq_comm,e.injective.eq_iff]
  let J := V.put * W
  have hj : J * Jᴴ = P := by
    rw [show J = V.put * W from rfl,conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ W _,hw,Matrix.mul_one,V.image]
  refine ⟨J,hj,?_⟩
  have hz := Matrix.l2_opNorm_conjTranspose_mul_self Jᴴ
  rw [conjTranspose_conjTranspose,hj,Matrix.l2_opNorm_conjTranspose] at hz
  nlinarith [projection_norm hp,norm_nonneg J]

def order (b : Bool) (k : ℕ) : Pair k ≃ Pair k :=
  if b then Equiv.prodComm _ _ else Equiv.refl _

def edge (b : Bool) (J : Matrix (Fin k) (Fin m) ℂ) :
    Matrix (Pair k) (Fin m × Fin k) ℂ :=
  (J ⊗ₖ (1 : CMatrix (Fin k))).submatrix (order b k) (Equiv.refl _)

def flank (b : Bool) (P : CMatrix (Fin k)) : CMatrix (Pair k) :=
  if b then (1 : CMatrix (Fin k)) ⊗ₖ P else P ⊗ₖ (1 : CMatrix (Fin k))

theorem edge_image (b : Bool) (J : Matrix (Fin k) (Fin m) ℂ) :
    edge b J * (edge b J)ᴴ = flank b (J*Jᴴ) := by
  unfold edge
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv _ _ (order b k) (Equiv.refl _) (order b k),
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  cases b
  · rfl
  · ext ⟨x,y⟩ ⟨u,v⟩
    change (J*Jᴴ) y v * (1 : CMatrix (Fin k)) x u =
      (1 : CMatrix (Fin k)) x u * (J*Jᴴ) y v
    exact mul_comm _ _

theorem edge_eval (b : Bool) (J : Matrix (Fin k) (Fin m) ℂ)
    (v : Fin m × Fin k → ℂ) (x : Pair k) :
    (edge b J *ᵥ v) x = entries (J * array v) (order b k x) := by
  simp [edge,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
    entries,Matrix.mul_apply,array]

theorem edge_norm (b : Bool) (J : Matrix (Fin k) (Fin m) ℂ) : ‖edge b J‖ ≤ ‖J‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  apply matrix_le _ (sq_nonneg _)
  intro v hv
  have he : lengthSq (edge b J *ᵥ v) = hs (J * array v)^2 := by
    rw [hs_sq]
    exact Fintype.sum_equiv (order b k) _ _ fun x => by rw [edge_eval]
  rw [he]
  refine (pow_le_pow_left₀ (hs_nonneg _) (hs_mul_left _ _) 2).trans ?_
  rw [mul_pow,hs_sq,entries_array,hv,mul_one]

theorem edge_gap (b : Bool) (J L : Matrix (Fin k) (Fin m) ℂ) :
    ‖edge b J - edge b L‖ ≤ ‖J-L‖ := by
  have he : edge b (J-L) = edge b J - edge b L := by
    ext i j
    simp [edge,sub_mul]
  rw [← he]
  exact edge_norm _ _

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
