import Accuracy.Optimal.Shared.Auxiliary.RetiredDirection

/-! # The damped comparison with the actual reported directions -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
open Gaussian Young

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T] {Q : CMatrix T}
  {n R : ℕ} (F : SphereRule T (n+1) (3*R))

def reportedLoss (Q : CMatrix T) (w : T → ℂ) (η : ℝ) : F.Outcome → ℝ
  | none => 1
  | some (_,j) => lossFactor R η w (unitize (Q *ᵥ F.sample j))

theorem active_gate (d : Bool) (hq : IsStarProjection Q) (hr : Fintype.card T ≤ R)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ o, reportedLoss F Q w η o • ((F.process Q o)ᴴ *
      baseValue (F.nextLen o) R (F.nextQ d Q o) w η * F.process Q o) ≤
      (Q * damp w η * Q) ⊗ₖ baseValue n R Q w η := by
  have hR := Fintype.card_pos.trans_le hr
  have h := F.process_negative hq hr ((projection_le hq w).trans hw) ha hb
  rw [compress_damp hq,baseValue_compress n R hq] at h
  refine le_trans ?_ h
  refine Finset.sum_le_sum fun o _ => ?_
  rw [F.process_pull d hq hR,baseValue_compress _ _ hq,F.process_pull_false hq hR]
  by_cases he : F.process Q o = 0
  · simp [he]
  refine smul_le_smul_of_nonneg_right ?_ ((wordPower_nonneg _ (damp_posDef hw ha
    (by linarith)).posSemidef.nonneg).posSemidef.conjTranspose_mul_mul_same _).nonneg
  rcases o with _ | ⟨s,j⟩
  · exact le_rfl
  exact unitize_loss ha hq w (F.unit j).le (retire_nonzero F hq hR he)

/-- The first version removes each recorded direction. The second
version uses the same physical instrument with a fixed active space. -/
def post (d : Bool) (Q : CMatrix T) (r : F.Route) : CMatrix T :=
  if d then F.routeQ Q r else Q

theorem post_proj (d : Bool) (hq : IsStarProjection Q) (r : F.Route) :
    IsStarProjection (post F d Q r) := by
  cases d
  · exact hq
  · exact F.routeQ_proj hq r

theorem post_support (d : Bool) (hq : IsStarProjection Q) (hr : 0 < R)
    (x₀ : T) (ph pa : ℝ) (r : F.Route) :
    ((1 : CMatrix T) ⊗ₖ retained (F.routeLen r) R (post F d Q r)) *
       F.route Q x₀ ph pa r = F.route Q x₀ ph pa r := by
  cases d
  · cases r <;> simp only [post,Bool.false_eq_true,ite_false,SphereRule.route,
      SphereRule.routeLen,Matrix.mul_smul,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,(retained_proj n R hq).isIdempotentElem.eq]
    rename_i o
    have hs := F.process_support false hq hr o
    rw [F.nextQ_false] at hs
    rw [← Matrix.mul_assoc,reset_mul,Matrix.mul_assoc,hs]
  · exact F.route_support hq hr x₀ ph pa r

end QuantumSwitch.Accuracy.Optimal.Shared.Auxiliary
