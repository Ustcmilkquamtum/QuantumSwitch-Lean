import Accuracy.Optimal.Shared.ProcessBound
import Accuracy.Optimal.Shared.RoutePull

/-! # The released test gain is paid for by the helper decrement -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian

variable {T : Type} [Fintype T] [DecidableEq T] {Q : CMatrix T}

theorem ordinaryEffect_total (hq : IsStarProjection Q) (w : T → ℂ)
    (ph pa η θ : ℝ) :
    ordinaryEffect Q (boost w θ) ph pa + ph • (Q * damp w η * Q) =
      1 - (ph * η - pa * (Real.exp θ - 1)) • (Q * ray w * Q) := by
  rw [ordinaryEffect,boost,damp,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_one,hq.isIdempotentElem.eq,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,
    smul_sub,smul_sub,smul_smul,smul_smul,sub_smul,sub_smul,sub_smul,one_smul]
  abel

omit [DecidableEq T] in
theorem kron_left_mono {U : Type} [Fintype U]
    {A B : CMatrix T} {M : CMatrix U} (hab : A ≤ B) (hm : 0 ≤ M) :
    A ⊗ₖ M ≤ B ⊗ₖ M := by
  have ht : B ⊗ₖ M - A ⊗ₖ M = (B - A) ⊗ₖ M := by
    ext
    simp [Matrix.kroneckerMap_apply,sub_mul]
  rw [Matrix.le_iff,ht]
  exact (Matrix.le_iff.mp hab).kronecker hm.posSemidef

theorem SphereRule.route_bound [Nonempty T] {n R : ℕ}
    (F : SphereRule T (n+1) (3*R)) (hq : IsStarProjection Q)
    (hr : Fintype.card T ≤ R) {ph pa : ℝ} (hh : 0 ≤ ph)
    (hp : 0 ≤ pa) (ht : ph + pa ≤ 1) (x0 : T) {w : T → ℂ} (hw : lengthSq w ≤ 1)
    {η θ : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) (hc : pa * (Real.exp θ - 1) ≤ ph * η) :
    ∑ r, (F.route Q x0 ph pa r)ᴴ *
      (releaseFactor w θ r ⊗ₖ liveValue (F.routeLen r) R (F.routeQ Q r) w η) *
        F.route Q x0 ph pa r ≤
      (1 : CMatrix T) ⊗ₖ liveValue n R Q w η := by
  have he := F.route_pull hq hh hp ht x0 (boost w θ)
    (fun m P => liveValue m R P w η) (liveValue_active n R hq w η)
  unfold releaseFactor
  rw [he]
  refine le_trans (add_le_add le_rfl
    (smul_le_smul_of_nonneg_left (F.process_bound hq hr hw ha hb) hh)) ?_
  rw [← smul_kronecker,← add_kronecker,ordinaryEffect_total hq]
  apply kron_left_mono _ (liveValue_nonneg n R hq hw ha hb)
  apply sub_le_self
  apply smul_nonneg (sub_nonneg.mpr hc)
  have h := ((ray_nonneg w).posSemidef.conjTranspose_mul_mul_same Q).nonneg
  rwa [show Qᴴ = Q from hq.isSelfAdjoint] at h

end QuantumSwitch.Accuracy.Optimal.Shared
