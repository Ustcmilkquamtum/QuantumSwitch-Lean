import Accuracy.Optimal.Shared.Calibration.Exact

/-! # The first correction on each output row -/

open Matrix QIT
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace QuantumSwitch.Accuracy.Optimal.Shared.Calibration
open Lower.Frame

variable {k n : ℕ} {c δ : ℝ} {p : Orient (Pair k) n}
  {P : Cuts k n} {t : Fin n → ℂ}

def budget (n : ℕ) : ℝ := 2*n*(4*unitDebt n)
def firstCost (c : ℝ) (n : ℕ) := basicCost n + 2*budget n / Real.sqrt c + budget n
def lastCost (c : ℝ) (n : ℕ) := 2*budget n / Real.sqrt c + 2*budget n

theorem budget_pos [NeZero n] : 0 < budget n := by
  have hn := NeZero.pos n
  have h := unitDebt_pos n
  unfold budget
  positivity

theorem error_range (hP : Admissible c P) (a d : Fin n) :
    mask P a * orientationError p P.1 P.2 (direct p P) t a d =
      orientationError p P.1 P.2 (direct p P) t a d := by
  change mask P a * (direct p P a * (p d).valᴴ -
    (if a = d then t a • mask P a else 0)) = _
  rw [Matrix.mul_sub,← Matrix.mul_assoc,direct_range hP]
  by_cases had : a = d
  · rw [ite_eq_left had,Matrix.mul_smul,(hP.proj a).isIdempotentElem.eq,
      orientationError,ite_eq_left had]
    rfl
  rw [ite_eq_right had,Matrix.mul_zero,orientationError,ite_eq_right had]

variable [NeZero k] [NeZero n]

theorem first_correction (hc : 0 < c) (hp : SpreadOut ⌊c*k⌋₊ δ p)
    (hδ : 0 ≤ δ) (hs' : n*δ ≤ 1/2) (hP : Admissible c P) (h : baseForm p P t)
    (a : Fin n) :
    ∃ B, mask P a * B = B ∧ hs B ≤ budget n ∧
      ∀ d, CubeBound (orientationError p P.1 P.2 (direct p P) t a d - B*(p d).valᴴ)
        (firstCost c n / Real.sqrt k) := by
  choose G E he hg hh hr using fun d => (h.2 a d).project
    (cut_proj (hP.1 a)) (cut_proj (hP.2 a)) (error_range hP a d)
  have hx := mul_pos (by norm_num : (0:ℝ) < 4) (unitDebt_pos n)
  obtain ⟨B,hb,hi,hj⟩ := sweep_rounds hc hδ hs' hp k (Residual.start hr hh) hx
  refine ⟨B,hb,hi,?_⟩
  intro d
  rw [he,add_sub_assoc]
  refine ((hg d).add (hj d)).mono ?_
  have hs := mul_le_mul_of_nonneg_left (step_sqrt (k:=k)) (budget_pos (n:=n)).le
  unfold firstCost budget
  unfold budget at hs
  simp only [div_eq_mul_inv]
  linarith

theorem last_correction (hc : 0 < c) (h : Robust (2*c) p) (hP : Admissible c P)
    {B : CMatrix (Pair k)} (hb : hs B ≤ budget n) :
    ∃ F, receive p F = B ∧ (∀ a, mask P a * F a = F a) ∧
      (∀ a, hs (F a) ≤ 2*budget n) ∧
      ∀ a d, CubeBound (F a * (p d).valᴴ) (lastCost c n / Real.sqrt k) := by
  obtain ⟨F,hF,hf,hi,hj⟩ := restore_rounds hc h hP k budget_pos hb
  refine ⟨F,hF,hf,hi,fun a d => (hj a d).mono ?_⟩
  have hs := mul_le_mul_of_nonneg_left (step_sqrt (k:=k))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (budget_pos (n:=n)).le)
  unfold lastCost
  simp only [div_eq_mul_inv]
  linarith

end QuantumSwitch.Accuracy.Optimal.Shared.Calibration
