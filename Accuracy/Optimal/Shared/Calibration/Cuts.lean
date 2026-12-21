import Accuracy.Optimal.Shared.Calibration.Frequency

/-! # Product masks and the two complementary legs -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n m : ℕ} {c : ℝ}

abbrev Cuts (k n : ℕ) := (Fin n → CMatrix (Fin k)) × (Fin n → CMatrix (Fin k))

def Admissible (c : ℝ) (P : Cuts k n) : Prop :=
  (∀ a, FactorCut (P.1 a) c) ∧ (∀ a, FactorCut (P.2 a) c)

def mask (P : Cuts k n) (a : Fin n) : CMatrix (Pair k) := P.1 a ⊗ₖ P.2 a

theorem cut_proj {P : CMatrix (Fin k)} (hp : FactorCut P c) : IsStarProjection P :=
  ⟨hp.square,hp.adjoint⟩

theorem proj_tensor {P Q : CMatrix (Fin k)} (hp : IsStarProjection P)
    (hq : IsStarProjection Q) : IsStarProjection (P ⊗ₖ Q) := by
  refine ⟨?_,?_⟩
  · change (P ⊗ₖ Q) * (P ⊗ₖ Q) = _
    rw [← Matrix.mul_kronecker_mul,hp.isIdempotentElem.eq,hq.isIdempotentElem.eq]
  · change (P ⊗ₖ Q)ᴴ = _
    rw [conjTranspose_kronecker,show Pᴴ = P from hp.isSelfAdjoint,
      show Qᴴ = Q from hq.isSelfAdjoint]

theorem Admissible.proj {P : Cuts k n} (hp : Admissible c P) (a : Fin n) :
    IsStarProjection (mask P a) := proj_tensor (cut_proj (hp.1 a)) (cut_proj (hp.2 a))

theorem Admissible.unit {P : Cuts k n} (hp : Admissible c P) : ‖P‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => projection_norm (cut_proj (hp.1 i)),
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => projection_norm (cut_proj (hp.2 i))⟩

theorem flank_eq (b : Bool) (P : CMatrix (Fin k)) :
    flank b P = (edge b P).submatrix (Equiv.refl _) (order b k) := by
  cases b
  · rfl
  ext ⟨x,y⟩ ⟨u,v⟩
  change (1 : CMatrix (Fin k)) x u * P y v = P y v * (1 : CMatrix (Fin k)) x u
  exact mul_comm _ _

theorem flank_norm (b : Bool) (P : CMatrix (Fin k)) : ‖flank b P‖ ≤ ‖P‖ := by
  rw [flank_eq]
  have he : ‖(edge b P).submatrix (Equiv.refl _) (order b k)‖ = ‖edge b P‖ := by
    have h (A : CMatrix (Pair k)) : ‖A*Aᴴ‖ = ‖A‖^2 := by
      simpa only [conjTranspose_conjTranspose,l2_opNorm_conjTranspose,sq] using
        l2_opNorm_conjTranspose_mul_self Aᴴ
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← h,← h,conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]
    rfl
  exact he.le.trans (edge_norm b P)

theorem tensor_norm (P Q : CMatrix (Fin k)) : ‖P ⊗ₖ Q‖ ≤ ‖P‖ * ‖Q‖ := by
  have he : P ⊗ₖ Q = flank false P * flank true Q := by
    simp [flank,← Matrix.mul_kronecker_mul]
  rw [he]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (flank_norm _ _) (flank_norm _ _) (norm_nonneg _) (norm_nonneg _))

theorem mask_gap {P Q : Cuts k n} (hp : Admissible c P) (hq : Admissible c Q) (a : Fin n) :
    ‖mask P a - mask Q a‖ ≤ 2 * ‖P-Q‖ := by
  have he : mask P a - mask Q a =
      (P.1 a - Q.1 a) ⊗ₖ P.2 a + Q.1 a ⊗ₖ (P.2 a - Q.2 a) := by
    ext
    simp [mask,sub_mul,mul_sub]
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (tensor_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (projection_norm (cut_proj (hp.2 a)))).trans
        ((norm_le_pi_norm (P-Q).1 a).trans (le_max_left _ _)))
  exact (tensor_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (projection_norm (cut_proj (hq.1 a)))).trans
      ((norm_le_pi_norm (P-Q).2 a).trans (le_max_right _ _)))

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
