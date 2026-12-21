import Accuracy.Optimal.Shared.Calibration.Response

/-! # Equivariance and the commutant of a projection stabilizer -/

open Matrix QIT MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Gaussian Haar Precision

variable {T : Type} [Fintype T] [DecidableEq T] {P A : CMatrix T}

namespace Part

theorem stabilizes (V : Carrier P) (hp : IsStarProjection P) (U : Frame V.space) :
    Commute (rotate V hp U).val P := by
  change (put V U.val + (1-P)) * P = P * (put V U.val + (1-P))
  rw [Matrix.add_mul,Matrix.mul_add,put_left,put_right,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one]

theorem commutant (hp : IsStarProjection P) (ha : P*A = A)
    (h : ∀ U : Frame T, Commute U.val P → Commute U.val A) :
    ∃ t : ℂ, A = t • P ∧ ‖t‖ ≤ ‖A‖ := by
  by_cases hz : P = 0
  · rw [hz,Matrix.zero_mul] at ha
    exact ⟨0,by rw [← ha,zero_smul],by simp⟩
  let V := Carrier.ofProjection hp
  have hr : A*P = A := by
    have h₀ := (h _ (stabilizes V hp (-1))).eq
    change (put V (-(1 : CMatrix V.space)) + (1-P)) * A =
      A * (put V (-(1 : CMatrix V.space)) + (1-P)) at h₀
    have he : put V (-1) = -P := by rw [put,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_one,V.image]
    rw [he,Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul,Matrix.mul_neg,Matrix.sub_mul,
      Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,ha] at h₀
    have hv : (2:ℂ) • (A*P) = (2:ℂ) • A := by
      rw [two_smul,two_smul]
      calc
        _ = A + A + ((-A+(A-A))-(-(A*P)+(A-A*P))) := by abel
        _ = _ := by rw [h₀,sub_self,add_zero]
    exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) hv
  have hc (U : Frame V.space) : Commute U.val (V.putᴴ*A*V.put) := by
    have h₀ := (h _ (stabilizes V hp U)).eq
    change (put V U.val + (1-P)) * A = A * (put V U.val + (1-P)) at h₀
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      Matrix.mul_one,ha,hr,sub_self,add_zero,add_zero] at h₀
    have hl : V.putᴴ * put V U.val = U.val * V.putᴴ := by
      rw [put,← Matrix.mul_assoc,← Matrix.mul_assoc,V.iso,Matrix.one_mul]
    have hm : put V U.val * V.put = V.put * U.val := by
      rw [put,Matrix.mul_assoc _ V.putᴴ,V.iso,Matrix.mul_one]
    change U.val*(V.putᴴ*A*V.put) = (V.putᴴ*A*V.put)*U.val
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← hl,Matrix.mul_assoc V.putᴴ _ A,h₀,
      Matrix.mul_assoc _ _ V.put,Matrix.mul_assoc A,hm]
    simp only [Matrix.mul_assoc]
  obtain ⟨t,ht⟩ := scalar_of_unitary hc
  have he : A = t • P := by
    have h₁ := congrArg (fun X => V.put*X*V.putᴴ) ht
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,V.image,ha,Matrix.mul_assoc A,V.image,hr,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,V.image] at h₁
    exact h₁
  refine ⟨t,he,?_⟩
  have hn : ‖P‖ = 1 := by
    have hi := Matrix.l2_opNorm_conjTranspose_mul_self P
    rw [show Pᴴ = P from hp.isSelfAdjoint,hp.isIdempotentElem.eq] at hi
    nlinarith [norm_pos_iff.mpr hz]
  rw [he,norm_smul,hn,mul_one]

end Part

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
