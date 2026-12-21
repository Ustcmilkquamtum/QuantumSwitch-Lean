import Accuracy.Optimal.Shared.Calibration.Sweep

/-! # Restoring the exact average while staying in the surviving ranges -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame Gaussian

variable {k n : ℕ} {t c : ℝ} {B : CMatrix (Pair k)} {p : Orient (Pair k) n}
  {P R : Cuts k n} {X Q : CMatrix (Fin k)}

theorem trim_cut (hx : FactorCut X c) (hq : IsStarProjection Q) (he : X*Q = Q)
    (hr : Q.rank ≤ ⌊c*k⌋₊) : FactorCut (X-Q) (2*c) := by
  have hp := offset_projection (cut_proj hx) hq he
  refine ⟨hp.isSelfAdjoint,hp.isIdempotentElem.eq,?_⟩
  rw [show 1-(X-Q) = (1-X)+Q by abel]
  have hi : (Q.rank:ℝ) ≤ c*k :=
    (Nat.cast_le.mpr hr).trans (Nat.floor_le ((Nat.cast_nonneg _).trans hx.loss))
  exact (Nat.cast_le.mpr (rank_sum_le _ _)).trans (by
    rw [Nat.cast_add]
    linarith [hx.loss])

theorem SmallRight.adjoint_right [NeZero k] (h : SmallRight Bᴴ t) (U : Haar.Frame (Pair k)) :
    CubeBound (B*U.valᴴ) t := by
  intro x y u v hx hy hu hv
  rw [← test_flip,conjTranspose_mul,conjTranspose_conjTranspose,test_inner,action_mul]
  refine (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (pair_le hu hv)).trans ?_)
  exact ((action U.val).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (rotation_norm U)).trans (h x y hx hy))

variable [NeZero k]

theorem trimmed (hP : Admissible c P) (hc : 0 < c) (ht : 0 < t) (hB : hs B ≤ t)
    (p : Orient (Pair k) n) :
    ∃ R, Admissible (2*c) R ∧ (∀ a, mask P a * mask R a = mask R a) ∧
      ∀ a, SmallRight ((mask R a * (p a).val * B)ᴴ) ((t / Real.sqrt c) / Real.sqrt k) := by
  have h (a : Fin n) : hs (Bᴴ*(p a).valᴴ) ≤ t :=
    (hs_mul_right _ _).trans ((mul_le_of_le_one_right (hs_nonneg _)
      (adjoint_contract (rotation_norm _))).trans ((hs_adjoint _).trans_le hB))
  choose Q hQ he hr hv using fun a => crop (cut_proj (hP.1 a)) hc ht (h a)
  let R : Cuts k n := (fun a => P.1 a - Q a,P.2)
  have hR : Admissible (2*c) R :=
    ⟨fun a => trim_cut (hP.1 a) (hQ a) (he a) (hr a),(hP.mono (by linarith : c ≤ 2*c)).2⟩
  refine ⟨R,hR,?_,?_⟩
  · intro a
    change (P.1 a ⊗ₖ P.2 a)*((P.1 a-Q a) ⊗ₖ P.2 a) = _
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_sub,he,(hP.1 a).square,(hP.2 a).square]
    rfl
  intro a
  have hi := (hv a).leg (cut_proj (hR.1 a)) (cut_proj (hR.2 a))
  have hj : flank false (P.1 a-Q a)*mask R a = mask R a := by
    change (R.1 a ⊗ₖ (1 : CMatrix (Fin k)))*(R.1 a ⊗ₖ R.2 a) = _
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,(hR.1 a).square]
    rfl
  rw [conjTranspose_mul,conjTranspose_mul,
    show (mask R a)ᴴ = _ from (hR.proj a).isSelfAdjoint,← Matrix.mul_assoc]
  change SmallRight (Bᴴ*(p a).valᴴ*flank false (P.1 a-Q a)*mask R a) _ at hi
  rwa [Matrix.mul_assoc _ (flank false _),hj] at hi

def trimMap (p : Orient (Pair k) n) (R : Cuts k n) (B : CMatrix (Pair k)) (a : Fin n) :=
  mask R a * (p a).val * B

def receive (p : Orient (Pair k) n) (F : Fin n → CMatrix (Pair k)) :=
  avg (fun a => (p a).valᴴ * F a)

omit [NeZero k] in
theorem receive_trim (p : Orient (Pair k) n) (R : Cuts k n) (B : CMatrix (Pair k)) :
    B - receive p (trimMap p R B) = (1-frame p (mask R))*B := by
  rw [Matrix.sub_mul,Matrix.one_mul,frame,avg_mul]
  simp only [receive,trimMap,back,Matrix.mul_assoc]

theorem trim_size (hR : Admissible c R) (p : Orient (Pair k) n) (a : Fin n) :
    hs (trimMap p R B a) ≤ hs B :=
  (hs_mul_left _ _).trans (mul_le_of_le_one_left (hs_nonneg _)
    ((op_contract_right (rotation_norm _) _).trans (projection_norm (hR.proj a))))

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
