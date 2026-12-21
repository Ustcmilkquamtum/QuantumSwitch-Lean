import Accuracy.Optimal.Shared.Route

/-! # Exact effect of a routed site -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared

theorem prob_pull {A B : Type} [Fintype A] {p : ℝ} (hp : 0 ≤ p) (J : Matrix A B ℂ)
    (H : CMatrix A) :
    (Real.sqrt p • J)ᴴ * H * (Real.sqrt p • J) = p • (Jᴴ * H * J) := by
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← sq,Real.sq_sqrt hp]

variable {T : Type} [Fintype T] [DecidableEq T] {Q : CMatrix T}

theorem reset_comp {U V : Type} [Fintype U] [DecidableEq U] (x : T)
    (J : Matrix U V ℂ) (M : CMatrix U) :
    (reset x U * J)ᴴ * ((1 : CMatrix T) ⊗ₖ M) * (reset x U * J) = Jᴴ * M * J := by
  rw [conjTranspose_mul,Matrix.mul_assoc _ (reset x U)ᴴ,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (reset x U),reset_pull,← Matrix.mul_assoc]

def ordinaryEffect (Q A : CMatrix T) (ph pa : ℝ) : CMatrix T :=
  pa • (Q * A * Q) + pa • (1-Q) + (ph • (1-Q) + (1-ph-pa) • (1 : CMatrix T))

theorem ordinaryEffect_one (hq : IsStarProjection Q) (ph pa : ℝ) :
    ordinaryEffect Q 1 ph pa + ph • Q = 1 := by
  rw [ordinaryEffect,Matrix.mul_one,hq.isIdempotentElem.eq,smul_sub,smul_sub,
    sub_smul,sub_smul,one_smul]
  abel

namespace SphereRule

variable [Nonempty T] {n R : ℕ} (F : SphereRule T (n+1) (3*R))

theorem route_pull (hq : IsStarProjection Q) {ph pa : ℝ}
    (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph + pa ≤ 1) (x0 : T)
    (A : CMatrix T) (M : (m : ℕ) → CMatrix T → CMatrix (Words m T))
    (hm : retained n R Q * M n Q * retained n R Q = M n Q) :
    ∑ r, (F.route Q x0 ph pa r)ᴴ *
      ((if r.isTest then A else 1) ⊗ₖ M (F.routeLen r) (F.routeQ Q r)) *
        F.route Q x0 ph pa r =
      ordinaryEffect Q A ph pa ⊗ₖ M n Q +
        ph • ∑ o, (F.process Q o)ᴴ *
          M (F.nextLen o) (F.nextQ true Q o) * F.process Q o := by
  have hi : 0 ≤ 1 - ph - pa := by linarith
  have hp : (retained n R Q)ᴴ = retained n R Q := (retained_proj _ _ hq).isSelfAdjoint
  rw [Routing.sum]
  simp only [route,routeQ,routeLen,Routing.isTest,ite_true,Bool.false_eq_true,ite_false,
    prob_pull hh,prob_pull ha,prob_pull hi,reset_comp,conjTranspose_kronecker,conjTranspose_sub,
    conjTranspose_one,show Qᴴ = Q from hq.isSelfAdjoint,hp,← Matrix.mul_kronecker_mul,
    hm,Matrix.mul_one,hq.one_sub.isIdempotentElem.eq,ordinaryEffect,
    add_kronecker,smul_kronecker,Finset.smul_sum]
  abel

theorem route_complete (hq : IsStarProjection Q) (hr : 0 < R) {ph pa : ℝ}
    (hh : 0 ≤ ph) (ha : 0 ≤ pa) (ht : ph + pa ≤ 1) (x0 : T) :
    ∑ r, (F.route Q x0 ph pa r)ᴴ * F.route Q x0 ph pa r =
      (1 : CMatrix T) ⊗ₖ retained n R Q := by
  have hm : retained n R Q * retained n R Q * retained n R Q = retained n R Q := by
    rw [(retained_proj n R hq).isIdempotentElem.eq,(retained_proj n R hq).isIdempotentElem.eq]
  have h := F.route_pull hq hh ha ht x0 1 (fun m P => retained m R P) hm
  simp only [ite_self,Matrix.mul_assoc,F.route_support hq hr,F.process_support true hq hr] at h
  rw [F.process_complete hq hr,← smul_kronecker,← add_kronecker,
    ordinaryEffect_one hq] at h
  exact h

end SphereRule
end QuantumSwitch.Accuracy.Optimal.Shared
