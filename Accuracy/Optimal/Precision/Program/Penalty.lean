import Accuracy.Optimal.Precision.Program.Cell

/-! # Scalar accounting on the raw helper branch -/

noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Precision

open QIT Matrix Lower Lower.Frame Moments MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000

variable {k K q R : ℕ}
open Shared Gaussian
namespace Program

variable {η τ : ℝ} {w : Fin k → ℂ} {g : Bit}

theorem same_loss (S : Survivor k) {v : Fin k → ℂ} (hv : lengthSq v = 1) :
    groupPenalty R η (S.retire v).D w = groupPenalty R η S.D w * lossFactor R η w v := by
  have he : Shared.axis v = ray v := by
    simp only [Shared.axis,hv,inv_one,one_smul]
  have hf : realForm (S.retire v).D w = realForm S.D w + ‖star w ⬝ᵥ v‖^2 := by
    change realForm (S.D + Shared.axis v) w = _
    rw [he,show realForm (S.D + ray v) w = realForm S.D w + realForm (ray v) w by
      rw [realForm,realForm,realForm,add_mulVec,dotProduct_add,Complex.add_re],
      realForm_ray,← norm_star (star v ⬝ᵥ w),star_dotProduct,star_star]
  rw [groupPenalty,hf,groupPenalty,lossFactor,← Real.exp_add]
  congr 1
  ring

theorem origin (hr : 0 < R) (hw : lengthSq w ≤ 1)
    (ha : 0 ≤ η) (hb : η ≤ 1/4) (g : Bit) :
    budget R g w η (Bank.origin k K) ≤ Real.exp (2*η*R) • 1 := by
  have hh : penalty R g w η (Bank.origin k K) = 1 := by
    simp [penalty,groupPenalty,Bank.origin,Pool.empty,Survivor.all,realForm]
  rw [budget,hh,one_smul]
  let f (i : Key K) := if i = bx K g then Real.exp (2*η*R) else 1
  have h : ∏ i, f i = Real.exp (2*η*R) := by simp [f]
  refine le_trans ((Bank.origin k K).potential_upper
    (fun i => zero_le_one.trans (cell_lower hr hw ha hb i _)) f ?_) ?_
  · intro i
    by_cases hi : i = bx K g
    · subst i
      simp only [cell_self,Bank.origin,Pool.rawValue_empty,f,ite_true]
      exact le_rfl
    · simp only [cell_other hi,f,ite_eq_right hi,one_smul,le_refl]
  · rw [h]

variable [NeZero k]

theorem next_penalty (D : Bank k K) (o : D.Outcome R (bx K g)) :
    penalty R g w η (D.change (bx K g) o) =
      penalty R g w η D * ((D (bx K g)).cubature R).loss w η o := by
  rw [penalty,Bank.change_here,penalty]
  rcases o with _|⟨s,j⟩
  · simp [SphereRule.loss,Pool.next]
  · exact same_loss _ (((D (bx K g)).cubature R).unit j)


end Program

end QuantumSwitch.Accuracy.Optimal.Precision
