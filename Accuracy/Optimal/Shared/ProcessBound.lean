import Accuracy.Optimal.Shared.Process
import Accuracy.Optimal.Shared.Value

/-! # One-step potential comparison on the full input tensor product -/

open Matrix QIT
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared
open Gaussian Young
namespace SphereRule

variable {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {n R : ℕ} (F : SphereRule T (n+1) (3*R)) {Q : CMatrix T}

theorem process_pull (drop : Bool) (hq : IsStarProjection Q) (hr : 0 < R)
    (w : T → ℂ) (η : ℝ) (o : F.Outcome) :
    (F.process Q o)ᴴ * baseValue (F.nextLen o) R (F.nextQ drop Q o) w η * F.process Q o =
      (F.process Q o)ᴴ * wordPower (F.nextLen o) (damp w η) * F.process Q o := by
  have hp := F.process_support drop hq hr o
  have hh := congrArg Matrix.conjTranspose hp
  rw [conjTranspose_mul,
    show (retained (F.nextLen o) R (F.nextQ drop Q o))ᴴ =
      retained (F.nextLen o) R (F.nextQ drop Q o) from
        (retained_proj _ _ (F.nextQ_proj drop hq o)).isSelfAdjoint] at hh
  rw [baseValue,← Matrix.mul_assoc,← Matrix.mul_assoc,hh,
    Matrix.mul_assoc _ (retained _ _ _),hp]

theorem process_pull_false (hq : IsStarProjection Q) (hr : 0 < R)
    (w : T → ℂ) (η : ℝ) (o : F.Outcome) :
    (F.process Q o)ᴴ * baseValue (F.nextLen o) R Q w η * F.process Q o =
      (F.process Q o)ᴴ * wordPower (F.nextLen o) (damp w η) * F.process Q o := by
  simpa only [F.nextQ_false] using F.process_pull false hq hr w η o

theorem process_negative (hq : IsStarProjection Q) (hr : Fintype.card T ≤ R)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ o, F.loss w η o • ((F.process Q o)ᴴ * baseValue (F.nextLen o) R Q w η * F.process Q o) ≤
      (Q * damp w η * Q) ⊗ₖ baseValue n R Q w η := by
  have he := form_mono (F.gate_negative hr hw ha hb) (enqueue n R Q)
  rw [enqueue_pull n R hq,Matrix.mul_sum,Matrix.sum_mul] at he
  refine le_trans (le_of_eq ?_) he
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [F.process_pull_false hq (lt_of_lt_of_le Fintype.card_pos hr)]
  simp only [process,conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul]

theorem scale_le (hq : IsStarProjection Q) (w : T → ℂ) {η : ℝ}
    (ha : 0 ≤ η) (o : F.Outcome) :
    liveScale R (F.nextQ true Q o) w η ≤ liveScale R Q w η * F.loss (Q *ᵥ w) η o := by
  rcases o with _|⟨s,j⟩
  · rw [nextQ,loss,mul_one]
  · exact liveScale_cost hq w (F.unit j).le ha R

theorem process_bound (hq : IsStarProjection Q) (hr : Fintype.card T ≤ R)
    {w : T → ℂ} (hw : lengthSq w ≤ 1) {η : ℝ} (ha : 0 ≤ η) (hb : η ≤ 1/4) :
    ∑ o, (F.process Q o)ᴴ * liveValue (F.nextLen o) R (F.nextQ true Q o) w η * F.process Q o ≤
      (Q * damp w η * Q) ⊗ₖ liveValue n R Q w η := by
  have hR := lt_of_lt_of_le Fintype.card_pos hr
  have he := F.process_negative hq hr ((projection_le hq w).trans hw) ha hb
  rw [compress_damp hq,baseValue_compress n R hq] at he
  have hs : 0 ≤ liveScale R Q w η := (Real.exp_pos _).le
  unfold liveValue
  rw [kronecker_smul]
  refine le_trans ?_ (smul_le_smul_of_nonneg_left he hs)
  rw [Finset.smul_sum]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [Matrix.mul_smul,Matrix.smul_mul,F.process_pull true hq hR,
    ← F.process_pull_false hq hR,baseValue_compress _ _ hq,smul_smul]
  exact smul_le_smul_of_nonneg_right (F.scale_le hq w ha o)
    ((baseValue_nonneg _ _ hq hw ha hb).posSemidef.conjTranspose_mul_mul_same _).nonneg

end SphereRule
end QuantumSwitch.Accuracy.Optimal.Shared
